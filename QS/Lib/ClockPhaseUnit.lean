module

public import QS.Lib.ClockPhaseFaces
public import QS.Lib.ClockPhaseRemoval
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! At a unit of K the inverse shift has derivative -1. In that
coordinate the two leading equations fix K and make G vanish. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}
open PressurePlace.Face.ClockPhase

theorem k_value (h : Frame u r L) (hp : Bad u v) (hu : v.o u.K = 0) :
    ∃ k, Near v u.k k ∧ k ≠ 0 := by
  obtain ⟨a,ha⟩ := h.point hp
  obtain ⟨b,hb⟩ := ha.residue h.K (Or.inr hu.ge)
  have hn : b ≠ 0 := by
    rintro rfl
    exact hu.not_gt ((Near.zero.mp hb).resolve_left u.nK)
  obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
  have hk' : k ≠ 0 := fun h => hn (by rw [← hk,h]; norm_num)
  rw [Near,K,← hk,map_pow,sq_sub_sq] at hb
  rcases hb.factor with hh|hh
  · exact ⟨-k,by rwa [Near,map_neg,sub_neg_eq_add],neg_ne_zero.mpr hk'⟩
  exact ⟨k,hh,hk'⟩

theorem unit_speed (h : Frame u r L) (hp : Bad u v) (hu : v.o u.K = 0)
    (hs : Signed u v j) :
    let t := (u.shift j)⁻¹
    Near v (t*u.x) 1 ∧ Near v (t*u.p) 1 ∧ Near v (t*(u.p+c j*u.Y)) 2 := by
  obtain ⟨a,ha⟩ := h.point hp
  have hh := shift_pole hp (Or.inr hu.ge) hs.sq
  have ht := scale_small hh
  have hx := ht.mul (v.div_mem (v.const (j*u.n)) hu.le)
  have hx' := (near_one v).add (Near.zero.mpr hx)
  rw [add_zero] at hx'
  have he : Near v ((u.shift j)⁻¹*u.x) 1 := by
    convert hx' using 1
    rw [← inv_mul_cancel₀ (scale_ne hh),← mul_add,shift,sub_add_cancel]
  have hP := v.div_const (v.div_mem (ha.Dreg h.K (Or.inr hu.ge)) hu.le) 2
  rw [u.DK,mul_right_comm,mul_div_cancel_right₀ _ u.nK,map_ofNat,mul_div_cancel_left₀ _ two_ne] at hP
  have hl := (Near.zero.mpr (ht.mul hP)).add he
  rw [zero_add,← mul_add,← u.pn] at hl
  have hq := v.reg.mul_mem hs.bound (Or.inr hu.ge : u.K ∈ v.reg)
  rw [div_mul_cancel₀ _ u.nK] at hq
  refine ⟨he,hl,?_⟩
  have hz := (hl.add hl).sub (Near.zero.mpr (ht.mul hq))
  rw [sub_zero,one_add_one_eq_two] at hz
  convert hz using 1
  unfold q
  ring

theorem unit_test (h : Frame u r L) (hp : Bad u v) (hu : v.o u.K = 0)
    (hs : Signed u v j) (hb : u.B = 0) (hd : u.d₀ = 3) :
    Near v u.K (4*(u.d.profiles.I₂:ℂ)^2) ∧ v.small u.G ∧ v.small (q u j/u.K) := by
  obtain ⟨a,ha⟩ := h.point hp
  obtain ⟨k,hk,hk'⟩ := k_value h hp hu
  obtain ⟨hx,hp',hr⟩ := unit_speed h hp hu hs
  let t := (u.shift j)⁻¹
  have hh := shift_pole hp (Or.inr hu.ge) hs.sq
  have ht := scale_small hh
  have nt : t ≠ 0 := inv_ne_zero (scale_ne hh)
  have hR := Place.small.unit hr (by norm_num)
  have hq : t⁻¹*q u j ∈ v.reg := by
    have hg := v.reg.mul_mem (h.ordinary hp.1).2 (v.inv_mem hR.2.le)
    rw [norm_id _ hs.sq,mul_inv,mul_mul_mul_comm,mul_inv_cancel₀ (right_ne_zero_of_mul hR.1),
      mul_one,mul_comm] at hg
    exact hg
  obtain ⟨Q,hQ⟩ := ha.residue (mul_mem (inv_mem (inv_mem (h.shift j))) (h.q j)) hq
  obtain ⟨y,hy⟩ := slots h ha nt ht (zpow_one t) (inv_mem (h.shift j)) ht
    (inverse_rate h hp hs) (κ := 0) (by rwa [zpow_zero,one_mul]) hk' hx hp' hQ
  obtain ⟨hk₀,hQ₀⟩ := unit_values hs.sq hb hd hy
  rw [hQ₀] at hQ
  have hz := Near.zero.mp hQ
  have hG := hz.mul hr.reg
  change v.small (t⁻¹*q u j*(t*(u.p+c j*u.Y))) at hG
  rw [mul_mul_mul_comm,inv_mul_cancel₀ nt,one_mul,← norm_id _ hs.sq] at hG
  have hq' := hz.mul ht.regular
  rw [mul_right_comm,inv_mul_cancel₀ nt,one_mul] at hq'
  rw [← hk₀,div_eq_mul_inv]
  exact ⟨hk.sq,hG,hq'.mul (v.inv_mem hu.le)⟩

end
end QS.ClockCurve.Curve.PhaseTest
