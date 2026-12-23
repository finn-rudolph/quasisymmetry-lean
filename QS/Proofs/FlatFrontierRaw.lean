module

public import QS.Proofs.FlatFrontierBlock
public import QS.Proofs.FlatFrontierRotationTest
import Mathlib.Tactic.Linarith

/-! Pass from the coefficient and source bounds in the transport and constraint equations to
the linear tests. D is independent of the mode and of the level, e is
a bound for all rows of the forcing and their first derivatives. -/

@[expose] public section

namespace QS.FrontierOrbit

structure Raw (f : Path) (D Λ t e r : ℝ) (L₀ : Mat) (H : Vec) where
  A : Mat
  b : Vec →ₗ[ℂ] ℂ
  p : ℂ
  L : Mat
  h : Vec
  fast : ∀ v, ‖A v‖ ≤ D * Λ * ‖v‖
  slow : ∀ v, ‖b v‖ ≤ D * ‖v‖
  scalar : ‖p‖ ≤ D
  next : ∀ v, Λ * ‖L₀ v - L v‖ ≤ D * ‖v‖
  diff : Λ * ‖h-H‖ ≤ r
  U : ‖f.dU t - A (f.U t)‖ ≤ e
  W : ‖f.dW t - (b (f.U t) + p * f.W t)‖ ≤ e
  row : ‖L (f.U t) + f.W t • h‖ ≤ e
  V : ‖f.dV t - A (f.V t)‖ ≤ D * Λ * ‖f.U t‖ + e
  R : ‖f.dR t - (b (f.V t) + p * f.R t)‖ ≤ D * (‖f.U t‖ + ‖f.W t‖) + e
  rowX : ‖L (f.V t) + f.R t • h‖ ≤ D * (‖f.U t‖ + ‖f.W t‖) + e

variable {f : Path} {D Λ t e r B δ C : ℝ} {L₀ : Mat} {H : Vec}
    (h : Raw f D Λ t e r L₀ H) (hD : 1 ≤ D) (hc : 2*D+1 ≤ C) (hl : 1 ≤ Λ)
    (hb : Peak f B) (he : Λ * e ≤ δ * B) (hd : δ ≤ 1) (hr : ‖f.R t‖ * e ≤ B^2)

include h hD hc hl hb he hd

private theorem estimates :
    e ≤ δ * B ∧ D * Λ * ‖f.U t‖ + e ≤ C * Λ * B ∧
    D * (‖f.U t‖ + ‖f.W t‖) + e ≤ C * B := by
  have hp := hb.pos
  have hd' := zero_lt_one.trans_le hD
  have hl' := zero_lt_one.trans_le hl
  have h1 := (le_mul_of_one_le_left ((norm_nonneg _).trans h.U) hl).trans he
  have h2 := h1.trans (mul_le_of_le_one_left hp.le hd)
  refine ⟨h1,?_,?_⟩
  · have hu := mul_le_mul_of_nonneg_left (hb.fast t) (mul_pos hd' hl').le
    have hc' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show D+1 ≤ C by linarith) hl'.le) hp.le
    linarith [le_mul_of_one_le_left hp.le hl]
  · have hu := mul_le_mul_of_nonneg_left (add_le_add (hb.fast t) (hb.slow t)) hd'.le
    linarith [mul_le_mul_of_nonneg_right hc hp.le]

include hr

theorem Raw.transport : Transport f C Λ B δ t h.A h.b h.p := by
  have ⟨h1,h2,h3⟩ := estimates h hD hc hl hb he hd
  have hp := hr.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith : 1 ≤ C))
  have hk : D ≤ C := by linarith
  refine ⟨fun v => (h.fast v).trans ?_,fun v => (h.slow v).trans ?_,h.scalar.trans hk,
    h.U.trans h1,h.W.trans h1,h.V.trans h2,h.R.trans h3,
    (mul_le_mul_of_nonneg_left h.U (norm_nonneg _)).trans hp,
    (mul_le_mul_of_nonneg_left h.W (norm_nonneg _)).trans hp⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (zero_le_one.trans hl))
      (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

theorem Raw.test {s : ℝ} {y : Vec}
    (hlower : ∀ v, |s| * ‖v‖ ≤ C * ‖L₀ v‖)
    (hy : L₀ y + H = 0) (hy' : ‖y‖ ≤ δ) (hr' : r ≤ δ) :
    Test f C Λ B δ t s h.L L₀ h.h y := by
  have hl' := zero_le_one.trans hl
  have hδ := (norm_nonneg _).trans hy'
  refine ⟨hlower,fun v => (h.next _).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),hy',?_,
    (mul_le_mul_of_nonneg_left h.row hl').trans he,
    h.rowX.trans (estimates h hD hc hl hb he hd).2.2,?_⟩
  · have hh : h.L y + h.h = (h.h - H) - (L₀ y - h.L y) := by
      rw [eq_neg_of_add_eq_zero_left hy]
      abel
    rw [hh]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hl').trans ?_
    rw [mul_add]
    have hi := (h.next y).trans (mul_le_mul_of_nonneg_left hy' (zero_le_one.trans hD))
    linarith [h.diff,mul_le_mul_of_nonneg_right (show D+1 ≤ C by linarith) hδ]
  · exact (mul_le_mul_of_nonneg_left h.row (norm_nonneg _)).trans
      (hr.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith)))

end QS.FrontierOrbit
