module

public import QS.Lib.ParticularAlgSigned
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed


noncomputable section

/-! On the isotropic section X/p=0 and EG=−k²/2, use the unshifted
variables with a=−Y, Y=k²/(4G), b=jB, s=jS. -/

variable {F : Type} [CommRing F] {D : Derivation ℤ F F} {B S Y : F}

structure Axis (D : Derivation ℤ F F) (B S Y : F) : Prop where
  unit : IsUnit Y
  radial : D Y = 2*Y*(Y+1)
  beta : D B = Y*B + B^2 + S
  angular : D S = 16*B*Y + 5*S*Y + 4*Y^2 + B^2*(2-Y) + 2*B*S + B*Y^2 - 2*S - 8*Y
  cubic : -2*Y^3 + 7*Y^2*B - 24*Y^2 - 4*Y*B^2 + 26*Y*B - Y^2*S - 7*Y*S -
    68*Y - B^3 + 6*B^2 + B*S*Y + B*S - 20*B - S^2 - 16*S - 16 = 0

def tangent (B S Y : F) := Y*B+B^2+S-2*(B-2)*(Y+1)

theorem Axis.system (h : Axis D B S Y) : Slopes.System D (B-2) (tangent B S Y) Y := by
  have h₂ : D 2 = 0 := D.map_natCast 2
  refine ⟨?_,?_,h.radial,?_⟩
  · rw [map_sub,h₂,h.beta,tangent]
    ring
  · simp only [tangent, pow_two,map_sub,map_add,D.leibniz,smul_eq_mul,D.map_one_eq_zero,
      h₂,h.radial,h.beta,h.angular]
    ring
  · unfold Slopes.cubic tangent
    linear_combination h.cubic

theorem Axis.product [Algebra ℂ F] (h : Axis D B S Y) :
    (B-2)*(B-(2+Y))*(B-(2-Y)) = 0 := by
  linear_combination h.system.product h.unit

end

end QS.ParticularAlg.Signed
