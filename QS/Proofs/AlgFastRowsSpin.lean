module

public import QS.Proofs.AlgFastRowsSupport
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The fourth-order product and C₃ force scalar t and scalar L R. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open HahnSeries LaurentSeries Cert ActiveClock Packed

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {w : Frame p s F}


theorem shifted_spin (h : Tests w) (g : LowData w) (hc : spinTest = true) :
    -48 * point w 53 + point w 4 * (12 * point w 6^2) ∈ ground F := by
  have he := minus_multiple (at_row (h.spin 3 (by decide)))
    (at_row (h.radial 2 (by decide))) (scale 18 (v 4))
  have hr := subst_energy g.energy (killed g.vanish he)
  have hv := (scaled_val (-48) (var (point w) 53)).add ((var _ 4).mul
    ((scaled_val 72 (var _ 1).square).add (scaled_val 48 (var _ 6).square)))
  have ht := (Known.start g).scaled hr hv hc (by decide)
  have hs : 72 * point w 1^2 + 48 * point w 6^2 = 12 * point w 6^2 := by
    linear_combination 36 * g.square
  simpa only [Int.cast_neg,Int.cast_ofNat,hs] using ht

theorem scalar_spin {J : Set ℝ} (hc : Chart p J s) (h : Tests w)
    (g : LowData w) (hs : spinTest = true) :
    point w 4 ∈ ground F ∧ point w 53 ∈ ground F := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have hm := Known.start g
  have hn := transverse hc w
  have ht := shifted_spin h g hs
  have he : 12 * point w 6^2 ∈ ground F :=
    mul_mem (ofNat_mem _ _) (pow_mem (hm 6 (by decide)) _)
  have huv : point w 4 ∈ ground F := by
    rcases mul_eq_zero.mp g.prod with hh | hh
    · have ha : offset w ∈ ground F := sub_mem (mul_mem (ofNat_mem _ _)
        (hm 35 (by decide))) (mul_mem (hm 3 (by decide)) (hm 37 (by decide)))
      rw [eq_neg_of_add_eq_zero_left hh]
      exact neg_mem ha
    · rw [hh,mul_zero,zero_add] at ht
      have ha : (12:F)*point w 6^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
      simpa only [mul_div_cancel_right₀ _ ha] using div_mem ht he
  refine ⟨huv,?_⟩
  have hl := sub_mem ht (mul_mem huv he)
  rw [add_sub_cancel_right] at hl
  simpa only [mul_div_cancel_left₀ _ (show (-48:F) ≠ 0 by norm_num)] using
    div_mem hl (neg_mem (ofNat_mem (ground F) 48))

theorem scalar_x3 (h : Tests w) (g : LowData w) (hc : scalarX = true) :
    point w 39 ∈ ground F ∧ point w 42 ∈ ground F := by
  have hm := Known.start g
  have hx : point w 39 ∈ ground F := by
    change w.X.coeff 2 ∈ _
    rw [g.energy]
    exact neg_mem (add_mem (pow_mem (hm 1 (by decide)) 2) (pow_mem (hm 6 (by decide)) 2))
  exact ⟨hx,(hm.cons hx).scaled (killed g.vanish (at_row (h.ric 3 (by decide))))
    (var _ 42) hc (by decide)⟩

end

end QS.ParticularAlg.Fast.Rows.Code.Low
