module

public import QS.Lib.ClockOrdinaryPoleBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The logarithmic slope b is positive at an ordinary pole. Distinguish
P=O(k) and k=o(P). On the latter branch the signed component must
cancel. On the former the speed may still be fractional. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

variable {u : Curve} {v : Place} (h : OrdinaryPole u v) {x r y : ℂ}

def mid (b x r y : ℂ) : Values := ⟨1,r,0,x,1,y,1,b⟩
def highSpeed (b x y : ℂ) : Values := ⟨0,1,0,x,1,y,b,b⟩

def Middle (u : Curve) (v : Place) (x r y : ℂ) :=
  Chart u v u.P u.k (mid (slope u v) x r y)

def Steep (u : Curve) (v : Place) (x y : ℂ) :=
  Chart u v u.P u.P (highSpeed (slope u v) x y)

include h

theorem kLow : v.small (u.k/u.k^2/u.P^2) := by
  convert (v.small_inv h.pole).mul (v.reg.pow_mem (v.inv_mem h.P_pole.le) 2) using 1
  have hk := u.nk
  rw [inv_pow]
  field_simp

theorem pLow : v.small (u.P/u.k^2/u.P^2) := by
  convert (v.small_inv h.P_pole).mul (v.reg.pow_mem (v.inv_mem h.pole.le) 2) using 1
  have hp := nP u
  rw [inv_pow]
  field_simp

theorem residue_x (hx : Near v (u.x/u.P) x) : x = 0 ∨ x = (slope u v:ℂ) := by
  have ht : v.small (u.Y/u.k^2/u.P^2) := by
    rcases h.spin with hy|hy
    · convert h.kLow.mul hy using 1
      have hk := u.nk
      field_simp
    · convert h.pLow.mul hy using 1
      have hp := nP u
      field_simp
  have hh := (h.ric (P_mem u) (nP u) (v.small_inv h.P_pole) hx
    (self v (nP u))).eq (Near.zero.mpr ht)
  rw [div_eq_zero_iff,mul_one,pow_two,← mul_sub,mul_eq_zero] at hh
  exact (hh.resolve_right (mul_ne_zero two_ne_zero u.nn)).imp id (fun e => (sub_eq_zero.mp e).symm)

theorem charts : (∃ x r y, Middle u v x r y) ∨ ∃ x y, Steep u v x y := by
  obtain ⟨x,hx⟩ := h.value (div_mem u.state.2.2.2.1 (P_mem u)) h.tilt
  have hp := self v (nP u)
  have he := v.small_inv h.P_pole
  rcases le_or_gt (v.o u.k) (v.o u.P) with hr|hr
  · have hb := bounded (f := u.P) u.nk hr
    have hy : u.Y/u.k ∈ v.reg := h.spin.elim id fun he => by
      simpa only [div_mul_div_cancel₀ (nP u)] using v.reg.mul_mem he hb
    obtain ⟨r,hr⟩ := h.value (div_mem (P_mem u) u.state.1) hb
    obtain ⟨y,hy⟩ := h.value (div_mem u.state.2.2.2.2.2 u.state.1) hy
    exact Or.inl ⟨x,r,y,h,nP u,u.nk,P_mem u,u.state.1,he,self v u.nk,hr,Near.zero.mpr h.kLow,
      hx,hp,hy,by simp [mid,h.rate_k],by simp [mid,slope]⟩
  have hb := less (f := u.k) (nP u) hr
  have hy : u.Y/u.P ∈ v.reg := h.spin.elim (fun he => by
    simpa only [div_mul_div_cancel₀ u.nk] using v.reg.mul_mem he hb.regular) id
  obtain ⟨y,hy⟩ := h.value (div_mem u.state.2.2.2.2.2 (P_mem u)) hy
  exact Or.inr ⟨x,y,h,nP u,nP u,P_mem u,P_mem u,he,Near.zero.mpr hb,hp,Near.zero.mpr h.pLow,
    hx,hp,hy,by simp [highSpeed,slope],by simp [highSpeed,slope]⟩

omit h

namespace Steep

variable (g : Steep u v x y)
include g

theorem gt : 1 < slope u v := by
  have hx := (Near.zero.mp (Chart.K g)).resolve_left (div_ne_zero u.nk (nP u))
  rw [v.law.div u.nk (nP u)] at hx
  rw [slope,rate,lt_div_iff_of_neg (Chart.toOrdinaryPole g).pole]
  linarith

theorem cancelled : y^2 = -(1+x)^2 := by
  have hh := Chart.Q_eq g
  simp only [Values.Q,highSpeed] at hh
  have hb : (slope u v:ℂ) ≠ 0 := by exact_mod_cast (Chart.toOrdinaryPole g).positive.ne'
  rcases (Chart.toOrdinaryPole g).residue_x (Chart.X g) with h₀ | h₀
  · change x = 0 at h₀
    rw [h₀] at hh ⊢
    apply mul_left_cancel₀ hb
    apply mul_left_cancel₀ (show (3:ℂ)*slope u v-2 ≠ 0 by
      exact_mod_cast (show 3*slope u v-2 ≠ 0 by linarith [g.gt]))
    linear_combination hh/8
  · change x = _ at h₀
    rw [h₀] at hh ⊢
    apply mul_left_cancel₀ hb
    linear_combination -hh/20

end Steep

namespace Middle

variable (g : Middle u v x r y)
include g

theorem dichotomy : r = 0 ∨ slope u v = 1 := by
  by_cases hr : r = 0
  · exact Or.inl hr
  have ht := (Place.small.unit (Chart.R g) hr).2
  rw [v.law.div (nP u) u.nk] at ht
  exact Or.inr (by rw [slope,rate,sub_eq_zero.mp ht]; exact (Chart.toOrdinaryPole g).rate_k)

omit g in
theorem fast (g : Middle u v 0 r y) : r^2 = -1/4 ∧ y = 0 := by
  have hq := Chart.Q_eq g
  have hc := Chart.C_eq g
  simp only [Values.Q,Values.C,mid] at hq hc
  rcases g.dichotomy with hr|hb
  · rw [hr] at hq hc
    have hp := (Chart.toOrdinaryPole g).positive
    have hn : (slope u v:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hh : 1+4*y^2 = 0 := by
      apply mul_left_cancel₀ hn
      linear_combination hq/2
    have ht : y = 0 := by
      apply mul_left_cancel₀ (show 3*(slope u v:ℂ)+9 ≠ 0 by
        exact_mod_cast (show 3*slope u v+9 ≠ 0 by linarith))
      linear_combination hc/6-4*y*(slope u v:ℂ)*hh
    norm_num [ht] at hh
  rw [hb,Rat.cast_one] at hq hc
  have hy : y = 0 := by linear_combination hc/72 - y*hq/6
  rw [hy] at hq
  exact ⟨by linear_combination hq/8,hy⟩

end Middle
end

end QS.ClockCurve.Curve.OrdinaryPole
