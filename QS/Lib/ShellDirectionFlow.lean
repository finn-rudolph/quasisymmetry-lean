module

public import QS.Lib.ShellDirectionParam
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Tangency along each parametrized cone. The speed of the polynomial
parameter includes the change of scale. The coefficient `m` in `System`
is its Euler correction. -/

@[expose] public section

namespace QS.IndependentClock.Shell.Direction

noncomputable section

open Polynomial Pole.Formula

private def flow (r : ℂ[X]) : Derivation ℤ ℂ[X] ℂ[X] :=
  (mkDerivation ℂ r).restrictScalars ℤ

private theorem flow_apply (r f : ℂ[X]) : flow r f = derivative f * r := rfl

private theorem vertical_flow (j : ℂ) (hj : j^2+1 = 0) :
    System (flow (2*C j+2*X)) (slots 0 0 0 1 X (2*C j)) 2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,quartic_V _ _ (sign_C hj)⟩ <;>
    erw [flow_apply] <;>
    norm_num [slots,derivative_mul,
      radial,angular,value,add,mul,p,x,a,b,s,t]

private theorem angle_row :
    value (slots 0 (1-2*X^2) (1+2*X^2-4*X) 0 (4*X) (-8*X*(1-2*X^2) : ℂ[X])) quartic = 0 := by
  rw [show -8*X*(1-2*X^2) = (-2*(1-2*X^2)*(4*X) : ℂ[X]) by ring]
  exact quartic_A _ _ _ (conic _)

private theorem angle_flow :
    System (flow (4*X^2-2*X-4*X^3))
      (slots 0 (1-2*X^2) (1+2*X^2-4*X) 0 (4*X) (-8*X*(1-2*X^2))) (4*X-8*X^2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,angle_row⟩ <;>
    erw [flow_apply] <;>
    norm_num [slots,derivative_mul,
      derivative_pow,map_ofNat,radial,angular,value,add,mul,p,x,a,b,s,t] <;> ring

-- All six velocities after the quadratic parametrization of I.
set_option maxHeartbeats 800000 in
private theorem iso_flow (j : ℂ) (hj : j^2+1 = 0) :
    System (flow (-(1+4*X)*X*(1+2*X)))
      (slots (1+4*X) (X*(1+4*X)) (-C j*(X*(1+4*X))) (-X)
        (C j*(-X+2*(X*(1+4*X)))) (-C j*(2*(-X)^2+4*(X*(1+4*X))^2)))
      (-4*X*(1+2*X)-(1+4*X)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,quartic_I _ _ _ _ (sign_C hj) (relation _)⟩
  all_goals
    erw [flow_apply]
    norm_num [slots,derivative_mul,
      derivative_pow,map_ofNat,radial,angular,value,add,mul,p,x,a,b,s,t]
  · ring
  · linear_combination -X^2*(4*X+1)*(8*X+1)*(sign_C hj)
  · ring
  · ring
  · ring
  linear_combination 4*X^3*C j*(4*X+1)*(8*X+1)^2*(sign_C hj)

/-- No expansion of higher jets is needed on the three curves. -/
theorem jets_vanish (i : Fin 10) : Vanishes (J i) := by
  constructor
  · intro j hj
    rw [eval_J]
    exact Lie.zero (vertical_flow j hj) _
  · unfold onA
    rw [eval_J]
    exact Lie.zero angle_flow _
  intro j hj
  rw [eval_J]
  exact Lie.zero (iso_flow j hj) _

end
end QS.IndependentClock.Shell.Direction
