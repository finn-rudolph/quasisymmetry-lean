module

public import QS.Lib.ClockPhaseFaces
public import QS.Lib.ClockPhaseRemoval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! At a simple zero of K the pole of the shift fixes the coefficient
of Kx. Then Kp is a unit, so neither common factor of Q,C vanishes. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}
open PressurePlace.Face

theorem simple_speed (h : Frame u r L) (hp : Bad u v) (hs : Signed u v j)
    (hz : Simple v u.K) :
    ∃ m : ℂ, m ≠ 0 ∧ m+1 ≠ 0 ∧ Near v (derivative ℂ u.K) (-(2*m*(j*u.n))) ∧
      Near v (u.K*u.x) ((m+1+m)*(j*u.n)) ∧ Near v (u.K*u.p) ((m+1)*(j*u.n)) := by
  obtain ⟨a,hw⟩ := h.point hp
  obtain ⟨b,hb⟩ := hw.residue (rational_D h.K) (hw.Dreg h.K hz.1.regular)
  have hn : b ≠ 0 := by rintro rfl; exact hz.2 (Near.zero.mp hb)
  have hj : j ≠ 0 := by intro e; have hh := hs.sq; simp [e] at hh
  let m := -b/(2*(j*u.n))
  have nh : 2*(j*u.n) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hj u.nn)
  have hd : Near v (derivative ℂ u.K) (-(2*m*(j*u.n))) := by
    rwa [mul_comm (2:ℂ) m,mul_assoc,show m * (2*(j*u.n)) = -b from
      div_mul_cancel₀ _ nh,neg_neg]
  have hx := ((Near.zero.mpr (hz.1.mul (remove h hp hs h.K hz))).add
    (Near.const v (j*u.n))).sub hd
  have hx' : Near v (u.K*u.x) ((m+1+m)*(j*u.n)) := by
    convert hx using 1
    · rw [canceled,shift]
      field_simp [u.nK]
      ring
    · ring
  have hy : Near v (u.K*u.p) ((m+1)*(j*u.n)) := by
    have hh := hx'.add (hd.mul (Near.const v (2:ℂ)⁻¹))
    rw [map_inv₀,map_ofNat] at hh
    convert hh using 1
    · rw [u.DK,u.pn,mul_assoc (2:Ser) u.K,mul_comm (2:Ser),mul_inv_cancel_right₀ two_ne]
      ring
    · ring
  refine ⟨m,div_ne_zero (neg_ne_zero.mpr hn) nh,?_,hd,hx',hy⟩
  intro he
  rw [he,zero_mul] at hy
  exact h.Kp_not_small hp hz.1 (Near.zero.mp hy)

theorem zero_test (h : Frame u r L) (hp : Bad u v) (hs : Signed u v j)
    (hz : Simple v u.K) (hb : u.B = 0) :
    v.small u.G ∧ v.small (q u j/u.K) ∧ (u.d.profiles.I₂:ℂ) = 0 := by
  obtain ⟨a,hw⟩ := h.point hp
  obtain ⟨m,hm,hm',hd,hx,hp'⟩ := simple_speed h hp hs hz
  obtain ⟨b,hq⟩ := hw.residue (div_mem (h.q j) h.K) hs.bound
  have hj : j ≠ 0 := by intro e; have hh := hs.sq; simp [e] at hh
  let Z := b/(j*u.n)
  have hZ : Z*(j*u.n) = b := div_mul_cancel₀ b (mul_ne_zero hj u.nn)
  have hk : v.small u.k := by
    have hh := hz.1
    rw [K,sq] at hh
    exact hh.factor.elim id id
  have hk' : Near v (u.k^(-1:ℤ)*u.k) 1 := by
    rw [zpow_neg_one,inv_mul_cancel₀ u.nk]; exact near_one _
  have hq' : Near v (u.K⁻¹*q u j) (Z*(j*u.n)) := by
    rwa [hZ,mul_comm,← div_eq_mul_inv]
  obtain ⟨y,hy⟩ := slots h hw u.nk hk (D := 2) (by rw [zpow_ofNat]; rfl) h.K hz.1 hd
    hk' one_ne_zero hx hp' hq'
  have he : values u y j 1 ((m+1+m)*(j*u.n)) ((m+1)*(j*u.n)) (Z*(j*u.n)) (2*m*(j*u.n)) =
      atData (-1) (profile u y) j m 4 Z := by
    unfold values atData
    have hn : profile u y 2 = u.n := rfl
    simp only [hn,Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add]
    ring_nf
  rw [he] at hy
  obtain ⟨hz',hi⟩ := zero_values hs.sq hb hm hm' hy
  rw [hz',zero_mul] at hZ
  rw [← hZ] at hq
  have hq₀ := Near.zero.mp hq
  refine ⟨?_,hq₀,hi⟩
  have hqr := v.reg.mul_mem hs.bound hz.1.regular
  rw [div_mul_cancel₀ _ u.nK] at hqr
  have hr := v.reg.sub_mem (v.reg.add_mem hp'.reg hp'.reg) (v.reg.mul_mem hz.1.regular hqr)
  convert hq₀.mul hr using 1
  rw [norm_id _ hs.sq]
  unfold q
  field_simp [u.nK]
  ring

end
end QS.ClockCurve.Curve.PhaseTest
