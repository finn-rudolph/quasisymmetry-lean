module

public import QS.Lib.ClockPhaseSlots
public import QS.Lib.ClockPhaseRemoval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! At a multiple zero, k/t stays regular for the inverse shift t.
The logarithmic derivative of K has at most a simple pole. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}

theorem log_mul {x y : Ser} (hx : x ≠ 0) (hy : y ≠ 0) :
    t*derivative ℂ (x*y)/(x*y) = t*derivative ℂ x/x + t*derivative ℂ y/y := by
  rw [derivative_mul]
  field_simp

theorem log_reg (ha : At u v a) (hm : t ∈ rational u) (ht : v.small t)
    (hf : f ∈ rational u) (hn : f ≠ 0) : t*derivative ℂ f/f ∈ v.reg := by
  suffices f ≠ 0 ∧ t*derivative ℂ f/f ∈ v.reg from this.2
  apply rational_factors _ _ _ _ hf hn
  · intro b hb
    exact ⟨(map_ne_zero c).mpr hb, by rw [derivative_C,mul_zero,zero_div]; exact v.reg.zero_mem⟩
  · intro b
    refine ⟨sep _ _,?_⟩
    have hr := v.reg.sub_mem ha.z.reg (v.const b)
    have hd := ha.Dreg (sub_mem (mem_adjoin_simple_self _ _) (C_mem _ _)) hr
    by_cases hz : v.small (u.z-c b)
    · rw [← ha.z.eq hz,mul_div_right_comm]
      by_cases he : t = 0
      · rw [he,zero_div,zero_mul]; exact v.reg.zero_mem
      have hh := ht.resolve_left he
      have hi := ha.small_div hm ht
      rw [← ha.z.eq hz] at hd
      exact v.reg.mul_mem hi hd
    exact v.div_mem (v.reg.mul_mem ht.regular hd) (le_of_not_gt (fun h => hz (Or.inr h)))
  · intro x y hx hy
    exact ⟨mul_ne_zero hx.1 hy.1,by rw [log_mul hx.1 hy.1]; exact v.reg.add_mem hx.2 hy.2⟩
  · intro x y hx hy
    have hh := div_ne_zero hx.1 hy.1
    have he := log_mul (t := t) hh hy.1
    rw [div_mul_cancel₀ _ hy.1] at he
    exact ⟨hh,by rw [eq_sub_of_add_eq he.symm]; exact v.reg.sub_mem hx.2 hy.2⟩

theorem scale_k (h : Frame u r L) (ha : At u v a) (ht : t ∈ rational u)
    (hs : Simple v t) (hz : v.small u.K) (hd : v.small (derivative ℂ u.K)) :
    t⁻¹*u.k ∈ v.reg := by
  have hn := (ha.simple ht hs.1 hs.2).1
  have hh := ha.divide ht hs.1 hs.2 h.K hz
  have hr := ha.Dreg (div_mem h.K ht) hh
  have he := congrArg (derivative ℂ) (div_mul_cancel₀ u.K hn)
  rw [derivative_mul,mul_comm (derivative ℂ _)] at he
  have hm := hd.sub (hs.1.mul hr)
  rw [← he,add_sub_cancel_left] at hm
  have hi := ha.divide ht hs.1 hs.2 (div_mem h.K ht) (hm.factor.resolve_right hs.2)
  apply sq_reg
  convert hi using 1
  rw [K]
  field_simp

theorem P_rat (h : Frame u r L) : u.P ∈ rational u := by
  rw [show u.P = u.p-u.x from (eq_sub_of_add_eq u.pn.symm)]
  exact sub_mem h.p h.x

theorem scale_P (h : Frame u r L) (ha : At u v a) (ht : t ∈ rational u)
    (hs : v.small t) (hd : Near v (derivative ℂ t) (-1)) (i : ℕ) :
    t^(1+(i:ℤ))*(derivative ℂ)^[i] u.P ∈ v.reg := by
  have hn := (ha.simple ht hs (hd.nz (by norm_num))).1
  have hh := v.div_const (log_reg ha ht hs h.K u.nK) 2
  have hm : t*u.P ∈ v.reg := by
    convert hh using 1
    rw [map_ofNat,u.DK]
    field_simp [u.nK,two_ne]
  obtain ⟨b,hb⟩ := ha.residue (mul_mem ht (P_rat h)) hm
  exact (jets ha ht hn hs hd (P_rat h) (l := 1) (b := b) (by rwa [zpow_one]) i).reg

theorem scale_Z (h : Frame u r L) (ha : At u v a) (hs : Signed u v j) (i : ℕ) :
    (derivative ℂ)^[i] (q u j/u.K) ∈ v.reg := by
  induction i with
  | zero => exact hs.bound
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ha.Dreg (rat_iter (div_mem (h.q j) h.K) i) ih

end
end QS.ClockCurve.Curve.PhaseTest
