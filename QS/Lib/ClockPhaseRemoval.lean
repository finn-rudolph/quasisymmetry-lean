module

public import QS.Lib.ClockPhaseShift
public import QS.Lib.ClockCurveExclusionLaurentA
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A rational pole of the signed shift is simple. Adding DT/T removes
it for any simple local parameter T. This only uses regularity of
(p-jY)/K, so the same correction works at a pole over K = 0. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}

def lift (u : Curve) (t : Ser) : Ser :=
  u.A + u.K * (derivative ℂ t / t) / c u.n

def canceled (u : Curve) (t : Ser) (j : ℂ) : Ser :=
  u.shift j + derivative ℂ t / t

def Good (u : Curve) (t : Ser) (v : Place) : Prop :=
  lift u t ∈ v.reg ∧ ((lift u t)^2+1)/u.K ∈ v.reg

def Simple (v : Place) (t : Ser) := v.small t ∧ ¬ v.small (derivative ℂ t)

theorem lift_star (u : Curve) (ht : laurentConj t = t) :
    laurentConj (lift u t) = lift u t := by
  rw [lift,map_add,u.cA,map_div₀,map_mul,u.cK,map_div₀,← derivative_laurentConj,ht,u.cn']

theorem lifted (u : Curve) (t : Ser) (j : ℂ) :
    lift u t = c j + u.K * (canceled u t j / c u.n) := by
  have hn := u.cn
  have hk := u.nK
  rw [lift,canceled,shift_eq_A]
  field_simp
  ring

theorem sign_conj (hj : j^2 = -1) : conj j = -j := by
  have he : (j-Complex.I)*(j+Complex.I) = 0 := by
    rw [mul_comm,← sq_sub_sq,Complex.I_sq,hj,sub_self]
  rcases mul_eq_zero.mp he with h|h
  · rw [sub_eq_zero.mp h,Complex.conj_I]
  rw [eq_neg_of_add_eq_zero_left h,map_neg,Complex.conj_I]

theorem scale_ne (hp : f ∉ v.reg) : f ≠ 0 := fun h => hp (Or.inl h)

theorem scale_small (hp : f ∉ v.reg) : v.small f⁻¹ :=
  v.small_inv (lt_of_not_ge (fun e => hp (Or.inr e)))

theorem Frame.shift (h : Frame u r L) (j : ℂ) : u.shift j ∈ rational u := by
  rw [shift_eq_A]
  exact mul_mem (C_mem _ _) (div_mem (sub_mem h.angle (C_mem _ _)) h.K)

theorem off_circle (h : Frame u r L) (hs : Signed u v j) (ha : At u v a) :
    (conj a)⁻¹ ≠ a := by
  intro he
  have hb := ha.bar
  rw [he] at hb
  have hr := v.reg.mul_mem hs.bound (h.ordinary ha.ord).1
  rw [div_mul_cancel₀ _ u.nK] at hr
  have hx := v.bar_mem.mp ((ha.same hb (sub_mem h.p (mul_mem (C_mem _ j) h.Y))).mp hr)
  change laurentConj (q u j) ∈ v.reg at hx
  rw [q,map_sub,map_mul,conj_c,sign_conj hs.sq,map_neg,p,Y,conj_jet,conj_jet] at hx
  apply hs.pole
  have hq := v.div_const (v.reg.add_mem hx hr) 2
  rw [map_ofNat,q] at hq
  change (u.p - -c j * u.Y + (u.p-c j*u.Y))/2 ∈ v.reg at hq
  rwa [show u.p - -c j * u.Y + (u.p-c j*u.Y) = 2*u.p by ring,
    mul_div_cancel_left₀ _ two_ne] at hq

theorem inverse_rate (h : Frame u r L) (hp : Bad u v) (hs : Signed u v j) :
    Near v (derivative ℂ (u.shift j)⁻¹) (-1) := by
  have hx := shift_pole hp (h.ordinary hp.1).1 hs.sq
  have hi := scale_small hx
  have hn := scale_ne hx
  have hr := v.reg.add_mem (v.reg.pow_mem (v.const u.n) 2)
    (v.reg.mul_mem (v.reg.mul_mem (v.reg.mul_mem (ofNat_mem _ 2)
      (v.const j)) (v.const u.n)) hs.bound)
  rw [Near,derivative_inv hn,u.shifted_rate hs.sq,map_neg,map_one]
  convert (hi.mul hi.regular).mul (v.reg.neg_mem hr) using 1
  unfold q
  field_simp
  ring

theorem remove (h : Frame u r L) (hp : Bad u v) (hs : Signed u v j)
    (ht : t ∈ rational u) (hs' : Simple v t) : canceled u t j ∈ v.reg := by
  obtain ⟨a,ha⟩ := h.point hp
  have hq := inverse_rate h hp hs
  have hx := shift_pole hp (h.ordinary hp.1).1 hs.sq
  have hn := scale_ne hx
  have hi := scale_small hx
  have hm := inv_mem (h.shift j)
  have he := ha.divide hm hi (hq.nz (by norm_num)) ht hs'.1
  have hd := ha.Dreg (div_mem ht hm) he
  rw [div_inv_eq_mul] at he hd
  have hr := v.reg.add_mem (v.reg.pow_mem (v.const u.n) 2)
    (v.reg.mul_mem (v.reg.mul_mem (v.reg.mul_mem (ofNat_mem _ 2)
      (v.const j)) (v.const u.n)) hs.bound)
  have hw := (hi.mul hd).sub (hs'.1.mul (v.reg.mul_mem hi.regular hr))
  rw [derivative_mul,u.shifted_rate hs.sq] at hw
  have hl : v.small (t * u.shift j + derivative ℂ t) := by
    convert hw using 1
    unfold q
    field_simp
    ring
  have h₀ := (ha.simple ht hs'.1 hs'.2).1
  have hv := ha.divide ht hs'.1 hs'.2
    (add_mem (mul_mem ht (h.shift j)) (rational_D ht)) hl
  rwa [add_div,mul_comm t,mul_div_cancel_right₀ _ h₀] at hv

theorem remove_good (h : Frame u r L) (hp : Bad u v) (hs : Signed u v j)
    (ht : t ∈ rational u) (hs' : Simple v t) : Good u t v := by
  have hx := v.div_const (remove h hp hs ht hs') u.n
  have hk := (h.ordinary hp.1).1
  rw [Good,lifted u t j]
  refine ⟨v.reg.add_mem (v.const _) (v.reg.mul_mem hk hx),?_⟩
  have hj : c j^2 = -1 := by rw [← map_pow,hs.sq,map_neg,map_one]
  convert v.reg.mul_mem hx (v.reg.add_mem (v.reg.mul_mem (ofNat_mem _ 2)
    (v.const j)) (v.reg.mul_mem hk hx)) using 1
  apply (div_eq_iff u.nK).mpr
  linear_combination hj

theorem unchanged (h : Frame u r L) (hv : v.o u.z = 0) (hp : u.F ∈ v.reg)
    (ht : t ∈ rational u) (hr : t ∈ v.reg) (hn : ¬ v.small t) : Good u t v := by
  have hk := (h.ordinary hv).1
  have ha := reg_A hk hp
  have hd : derivative ℂ t ∈ v.reg := by
    by_cases htr : ∀ x ∈ rational u, x ∈ v.reg
    · exact htr _ (rational_D ht)
    push Not at htr
    obtain ⟨x,hx,hp'⟩ := htr
    obtain ⟨a,hh⟩ := center hv hx hp'
    exact hh.Dreg ht hr
  have hx := v.div_const (v.div_mem hd (le_of_not_gt fun he => hn (Or.inr he))) u.n
  rw [Good,lift,mul_div_assoc u.K]
  refine ⟨v.reg.add_mem ha (v.reg.mul_mem hk hx),?_⟩
  convert v.reg.add_mem (v.reg.sub_mem (v.reg.mul_mem (ofNat_mem _ 2) hp) hk)
    (v.reg.mul_mem hx (v.reg.add_mem (v.reg.mul_mem (ofNat_mem _ 2) ha)
      (v.reg.mul_mem hk hx))) using 1
  apply (div_eq_iff u.nK).mpr
  linear_combination -u.F_id

end
end QS.ClockCurve.Curve.PhaseTest
