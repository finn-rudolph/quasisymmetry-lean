module

public import QS.Proofs.CoreZeroBounds
import QS.Lib.Vector3

/-! The tangential current derivative vanishes at support. Use the nonzero-speed affine identity
for the current. -/

@[expose] public section

namespace QS.CoreZero

noncomputable section

def Trial.tangentD (r : Trial) (f : E3 → ℝ) : Scalar :=
  fun j => ↑(fderiv ℝ f (r.x j) (r.L j))

namespace Background

theorem Critical.current_zero {b : Background} {W : Set E3} {p : ℕ → E3}
    (h : b.Critical W p) (hw : b.Ready W) (v : Amplitudes) :
    (b.trial p v).tangentD (current b.B b.Φ) = 0 := by
  funext j
  have he := h.level j
  rw [fderiv_eq_inner_gradient, b.core.extended.regular.speed _ (h.memU hw j),
    real_inner_smul_left] at he
  have hs := (mul_eq_zero.mp he).resolve_left (h.speed j)
  rw [← fderiv_eq_inner_gradient] at hs
  have hh := current_tangent b.fill b.core (h.memU hw j) (h.speed j) hs
  rw [h.strength, mul_zero] at hh
  change (fderiv ℝ (current b.B b.Φ) (p j) (binormal b.B (p j)) : ℂ) = 0
  rw [hh, Complex.ofReal_zero]

/-- Only the contracted differentiations of the transverse equations
are used. The exact multiplier is produced by the moving frame. -/
def Traces (b : Background) (W : Set E3) : Prop :=
  ∀ p, b.Critical W p → ∀ v : Amplitudes, ∃ k,
    (b.trial p v).TraceBounds (current b.B b.Φ) (b.sizes p) k

end Background

end

end QS.CoreZero
