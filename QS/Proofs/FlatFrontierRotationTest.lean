module

public import QS.Proofs.FlatFrontierLinearTest
public import QS.Proofs.FlatFrontierShearLimit
import QS.Proofs.FlatFrontierTransportTest
import Mathlib.Tactic.Linarith

/-! Combining the observation and transport bounds on a single meridian. -/

@[expose] public section

namespace QS.FrontierOrbit

structure Peak (f : Path) (B : ℝ) : Prop where
  pos : 0 < B
  fast : ∀ x, ‖f.U x‖ ≤ B
  slow : ∀ x, ‖f.W x‖ ≤ B
  peak : ∃ x, B ≤ ‖f.U x‖ ∨ B ≤ ‖f.W x‖

structure Tests (f : Path) (C Λ B δ : ℝ) (s : ℝ → ℝ) : Prop where
  rows : ∀ t, ∃ L L₀ h y, Test f C Λ B δ t (s t) L L₀ h y
  transport : ∀ t, ∃ A b p, Transport f C Λ B δ t A b p

theorem Tests.bounds {f : Path} {C K Λ B δ : ℝ} {s : ℝ → ℝ}
    (ht : Tests f C Λ B δ s) (hb : Peak f B) (hC : 1 ≤ C) (hK : 2*C ≤ K)
    (hl : 1 ≤ Λ) (hd : 0 ≤ δ)
    (hnear : ∀ x, ∃ t ≤ x, Λ * (x-t) ≤ K ∧ C^2 + C ≤ Λ * |s t|) :
    Bounds f K Λ B ((C+2)*δ) := by
  have he : δ ≤ (C+2)*δ := le_mul_of_one_le_left hd (by linarith)
  refine ⟨hb.pos,hd.trans he,hb.fast,hb.slow,hb.peak,?_,?_,?_,?_,?_⟩
  · intro t
    obtain ⟨_,_,_,ha⟩ := ht.transport t
    exact ha.first hC hK hb.pos he hd hl
  · intro t
    obtain ⟨_,_,_,ha⟩ := ht.transport t
    exact ha.second hC hK hb.pos he hd
  · intro t
    obtain ⟨_,_,_,ha⟩ := ht.transport t
    exact ha.firstX hC hK hl hb.pos (hb.slow t)
  · intro t
    obtain ⟨_,_,_,ha⟩ := ht.transport t
    exact ha.secondX hC hK hb.pos (hb.slow t)
  · intro x
    obtain ⟨t,ht',hx,hs⟩ := hnear x
    obtain ⟨_,_,_,_,ha⟩ := ht.rows t
    refine ⟨t,ht',hx,ha.small hC hl hs hb.pos hd (hb.slow t),?_⟩
    exact (ha.wedge hC hl hs hb.pos (hb.slow t)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (zero_le_one.trans hl))
        (sq_nonneg _))

end QS.FrontierOrbit
