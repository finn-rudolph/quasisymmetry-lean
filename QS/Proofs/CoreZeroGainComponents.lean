module

public import QS.Proofs.CoreZeroGainAmbient
import QS.Proofs.CoreVariationSecond
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The four scalar unknowns determine both vector variations. In
particular the tangential component of V costs no derivative. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def c := r.frame.normalForce
def speed := r.frame.speed
def sqSpeed := strengthSq r.b.B
def p₁ (x : E3) := -D r.N r.sqSpeed x / (2*r.speed x*r.c x)
def p₂ (x : E3) := -D r.L r.sqSpeed x / (2*r.speed x)
def tang := fixed r.p₁*r.phi+fixed r.p₂*r.psi

theorem sC : r.frame.Smooth r.c := r.frame.sForce
theorem sCinv : r.frame.Smooth r.c⁻¹ := r.sC.inv (fun _ hx => r.frame.force_ne hx)
theorem sSq : r.frame.Smooth r.sqSpeed := r.frame.sSpeed.pow 2

theorem sP₁ : r.frame.Smooth r.p₁ :=
  (r.frame.dir r.sSq r.frame.sN).neg.div
    ((contDiffOn_const.mul r.frame.sSpeed).mul r.sC) fun _ h =>
      mul_ne_zero (mul_ne_zero (by norm_num) (r.frame.speed_ne h)) (r.frame.force_ne h)

theorem sP₂ : r.frame.Smooth r.p₂ :=
  (r.frame.dir r.sSq r.frame.sL).neg.div
    (contDiffOn_const.mul r.frame.sSpeed) fun _ h =>
      mul_ne_zero (by norm_num) (r.frame.speed_ne h)

theorem ordT : r.Order 0 r.tang :=
  (r.ordU.mul (r.fixed_sm r.sP₁)).add (r.ordZ.mul (r.fixed_sm r.sP₂))

variable {x : E3}

theorem transverse (z) (hx : x ∈ r.frame.patch) :
    r.b.departure z x = inner ℝ (r.b.departure z x) (r.N x) • r.N x +
      r.psi z x • r.L x := by
  have e : inner ℝ (r.frame.b.B x) (r.b.departure z x) = 0 :=
    r.hw.setting.inner_field_varU _ _ (r.hw.within hx.1)
  rw [← r.frame.speed_smul hx,real_inner_smul_left] at e
  have d := r.frame.resolve hx (r.b.departure z x)
  rw [real_inner_comm (r.frame.T x), (mul_eq_zero.mp e).resolve_left
    (r.frame.speed_ne hx),zero_smul,zero_add] at d
  exact d

theorem expandU (z) (hx : x ∈ r.frame.patch) :
    r.b.departure z x = ((r.c x)⁻¹ * r.phi z x) • r.N x +
      r.psi z x • r.L x := by
  have d : r.phi z x = inner ℝ (r.b.departure z x) (r.N x)*r.c x := by
    change fderiv ℝ r.frame.pressure x (r.b.departure z x) = _
    conv_lhs => rw [r.transverse z hx,map_add,map_smul,map_smul]
    have e : fderiv ℝ r.frame.pressure x (r.L x) = 0 := r.frame.no_vertical hx
    rw [e,smul_zero,add_zero]
    rfl
  rw [d,mul_left_comm,inv_mul_cancel₀ (show r.c x ≠ 0 from r.frame.force_ne hx),mul_one]
  exact r.transverse z hx

theorem tang_eq (z) (hx : x ∈ r.frame.patch) :
    inner ℝ (r.b.second z x) (r.frame.T x) = r.tang z x := by
  have e : inner ℝ (r.frame.b.B x) (r.b.second z x) =
      -fderiv ℝ r.sqSpeed x (r.b.departure z x)/2 :=
    r.hw.setting.inner_field_varV _ _ (r.hw.within hx.1)
  rw [← r.frame.speed_smul hx,real_inner_smul_left,r.expandU z hx,map_add,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  rw [real_inner_comm]
  apply mul_left_cancel₀ (show r.speed x ≠ 0 from r.frame.speed_ne hx)
  change r.frame.speed x * inner ℝ (r.frame.T x) (r.b.second z x) =
    r.speed x*(r.p₁ x*r.phi z x+r.p₂ x*r.psi z x)
  rw [e]
  unfold p₁ p₂ D
  have m : r.speed x ≠ 0 := r.frame.speed_ne hx
  have n : r.c x ≠ 0 := r.frame.force_ne hx
  field_simp
  ring

theorem expandV (z) (hx : x ∈ r.frame.patch) :
    r.b.second z x = r.tang z x • r.frame.T x + r.chi z x • r.N x +
      r.eta z x • r.L x := by
  have h := r.frame.resolve hx (r.b.second z x)
  rw [r.tang_eq z hx] at h
  exact h

end Run

end
end QS.CoreZero.Orbit
