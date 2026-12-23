module

public import QS.Proofs.FlatFrontierDominance
import QS.Proofs.FlatFrontierQuotient
import Mathlib.Tactic.Linarith

/-! Norm estimates for the transverse wedge after dividing by W. The meridional derivative of the
logarithmic derivative costs O(Λ). -/

public section

namespace QS.FrontierOrbit

variable {f : Path} {L K Λ B ε : ℝ} (r : Regular f L K Λ) (h : Bounds f K Λ B ε)
  {D : ℝ} (hD : 1 ≤ D) (hw : ∀ x, B ≤ D * ‖f.W x‖)

include r h hD hw

theorem bound_Z (x : ℝ) :
    ‖f.dZ x‖ * B ≤ K * D^2 * (‖f.Y x‖ + B) := by
  have hn := (lt_of_lt_of_le h.pos (hw x))
  have hd := zero_lt_one.trans_le hD
  have hk := zero_lt_one.trans_le r.constant
  have hb := h.pos
  have hx : 0 < ‖f.W x‖ := pos_of_mul_pos_right hn hd.le
  have he := h.secondX x
  rw [← residual_Z (norm_pos_iff.mp hx),norm_mul,norm_pow,
    ← wedge_eq (norm_pos_iff.mp hx),norm_smul] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
  calc
    _ = ‖f.W x‖ ^ 2 * ‖f.dZ x‖ * B := by ring
    _ ≤ K * (B * ‖f.Y x‖ + B^2) * B := by
      exact mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_right (h.slow x) (norm_nonneg _)) _) hk.le)) hb.le
    _ = B^2 * (K * (‖f.Y x‖ + B)) := by ring
    _ ≤ (D * ‖f.W x‖)^2 * (K * (‖f.Y x‖ + B)) := by gcongr; exact hw x
    _ = _ := by ring

theorem bound_Y (x : ℝ) :
    ‖f.dY x‖ ≤ (K * D + K * D^2) * Λ * (‖f.Y x‖ + B) := by
  have hd := zero_lt_one.trans_le hD
  have hk := zero_lt_one.trans_le r.constant
  have hl := zero_lt_one.trans_le r.scale
  have hb := h.pos
  have hx : 0 < ‖f.W x‖ := pos_of_mul_pos_right (hb.trans_le (hw x)) hd.le
  have he := h.firstX x
  rw [← residual_Y (norm_pos_iff.mp hx),norm_smul,← wedge_eq (norm_pos_iff.mp hx),
    norm_smul] at he
  have ha : ‖f.dY x + f.dZ x • f.U x‖ ≤ K * D * Λ * (‖f.Y x‖ + B) := by
    apply le_of_mul_le_mul_left _ hx
    refine he.trans ?_
    calc
      _ ≤ K * Λ * (B * ‖f.Y x‖ + B^2) := by gcongr; exact h.slow x
      _ = K * Λ * (B * (‖f.Y x‖ + B)) := by ring
      _ ≤ K * Λ * (D * ‖f.W x‖ * (‖f.Y x‖ + B)) := by gcongr; exact hw x
      _ = _ := by ring
  have hb' : ‖f.dZ x • f.U x‖ ≤ K * D^2 * Λ * (‖f.Y x‖ + B) := by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (h.fast x) (norm_nonneg _)).trans
      ((bound_Z r h hD hw x).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) r.scale)
      (by positivity)
  have he' := norm_sub_le (f.dY x + f.dZ x • f.U x) (f.dZ x • f.U x)
  rw [add_sub_cancel_right] at he'
  rw [add_mul,add_mul]
  exact he'.trans (add_le_add ha hb')

end QS.FrontierOrbit
