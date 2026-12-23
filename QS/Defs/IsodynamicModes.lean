module

public import QS.Defs.IsodynamicReference
public import Mathlib.Analysis.Fourier.AddCircle

/-! Five scalar modes with the Fourier convention of `ZeroJoinMeridianModes`.
See `statements/IsodynamicJoinFixedModes.md`. -/

@[expose] public section

namespace QS.IsoJoin

noncomputable section

/-- Scalar Fourier coefficient along a spatial rotation, based at x. -/
def mode (d : IsoJoin) (g : E3 → ℝ) (x : E3) (n : ℤ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun φ => (g (rotatePoint d.o d.e φ x) : ℂ)) n

/-- Sum of the five complex moduli in the fixed-mode estimate. The fourth term
takes the P derivative of the normal component before taking its mode. -/
def modeSize (d : IsoJoin) (α : ℝ → ℝ) (x : E3) (n : ℤ) : ℝ :=
  ‖d.mode (d.y α) x n‖ + ‖d.mode d.normal x n‖ + ‖d.mode d.u x n‖ +
    ‖d.mode (along (d.P α) d.normal) x n‖ + ‖d.mode d.h x n‖

end
end QS.IsoJoin
