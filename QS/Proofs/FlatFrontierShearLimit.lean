module

public import QS.Proofs.FlatFrontierQuotientBounds
import QS.Proofs.FlatFrontierQuotient
import QS.Proofs.FlatFrontierPropagate
import Mathlib.Tactic.Linarith

/-! The small error regime imposes an absolute upper bound on the
frequency, by the meridional critical point of the logarithmic phase. -/

@[expose] public section

namespace QS.FrontierOrbit

noncomputable def factorY (K D : ℝ) :=
  (K*D + 1) * Real.exp ((K*D + K*D^2)*K)

noncomputable def cap (K D : ℝ) := K * (K * D^2) * (factorY K D + 1)

variable {f : Path} {L K Λ B ε : ℝ} (r : Regular f L K Λ) (h : Bounds f K Λ B ε)

include r h

theorem uniform_Y {D : ℝ} (hD : 1 ≤ D) (hw : ∀ x, B ≤ D * ‖f.W x‖) (x : ℝ) :
    ‖f.Y x‖ ≤ factorY K D * Λ * B := by
  obtain ⟨s,hs,hh,_,hu⟩ := h.observe x
  have hd := zero_lt_one.trans_le hD
  have hk := zero_lt_one.trans_le r.constant
  have hl := zero_lt_one.trans_le r.scale
  have hb := h.pos
  have hn (t) : f.W t ≠ 0 :=
    norm_pos_iff.mp (pos_of_mul_pos_right (hb.trans_le (hw t)) hd.le)
  have he : ‖f.Y s‖ ≤ K * D * Λ * B := by
    rw [← wedge_eq (hn s),norm_smul] at hu
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (hn s))
    refine hu.trans ?_
    calc
      _ = K * Λ * B * B := by ring
      _ ≤ K * Λ * B * (D * ‖f.W s‖) := by gcongr; exact hw s
      _ = _ := by ring
  have ha : (K*D + K*D^2) * Λ * (x-s) ≤ (K*D + K*D^2)*K := by rw [mul_assoc]; gcongr
  refine (propagate r.phase (fun t => deriv_Y r (hn t)) (bound_Y r h hD hw)
    (by positivity) hb.le hs ha).trans ?_
  unfold factorY
  calc
    _ ≤ (K * D * Λ * B + Λ * B) * Real.exp ((K*D + K*D^2)*K) :=
      mul_le_mul_of_nonneg_right (add_le_add he (le_mul_of_one_le_left hb.le r.scale))
        (Real.exp_pos _).le
    _ = _ := by ring

theorem shear_limit (he : (localFactor K + 1) * ε * globalFactor L K ≤ 1) :
    Λ ≤ cap K (globalFactor L K) := by
  let D := globalFactor L K
  have hD : 1 ≤ D := one_global r.pos r.constant
  have hw : ∀ x, B ≤ D * ‖f.W x‖ := slow_bound r h he
  obtain ⟨x,hx⟩ := critical r (nonzero r h he)
  have hk := zero_lt_one.trans_le r.constant
  have hl := zero_lt_one.trans_le r.scale
  have hb := h.pos
  apply le_of_mul_le_mul_right _ (mul_pos hl hb)
  calc
    _ = Λ^2 * B := by ring
    _ ≤ K * ‖f.dZ x‖ * B := mul_le_mul_of_nonneg_right hx hb.le
    _ ≤ K * (K * D^2 * (‖f.Y x‖ + B)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (bound_Z r h hD hw x) hk.le
    _ ≤ K * (K * D^2 * (factorY K D * Λ * B + Λ*B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (uniform_Y r h hD hw x) (le_mul_of_one_le_left hb.le r.scale))
        (by positivity)) hk.le
    _ = cap K D * (Λ * B) := by unfold cap; ring

end QS.FrontierOrbit
