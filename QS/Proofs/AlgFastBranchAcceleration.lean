module

public import QS.Proofs.AlgFastBranchPolar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Unscaled and scaled accelerations. In the angular pivot the
third radial derivative cancels identically. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Polar

open LaurentSeries TaylorField

noncomputable section

variable (w : Polar)

def e := derivative ℂ w.α * w.c^2
def f := derivative ℂ (derivative ℂ w.β) * w.c^3

def L := w.a-w.B*w.v
def M := w.a*w.v+w.B
def H := w.e+w.a^2-w.B^2
def N := w.S+2*w.a*w.B
def P := w.H-w.N*w.v
def U := w.H*w.v+w.N

theorem da (hp : w.p ≠ 0) : w.D w.a = w.e-w.L*w.a := by
  rw [a,w.D.leibniz,smul_eq_mul,smul_eq_mul,w.dc hp,w.apply w.α]
  unfold e L a
  ring

theorem ds (hp : w.p ≠ 0) : w.D w.S = w.f-2*w.L*w.S := by
  rw [S,w.D.leibniz,sq,w.D.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,w.dc hp,
    w.apply (derivative ℂ w.β)]
  unfold f L
  ring

theorem p1 (hp : w.p ≠ 0) : w.c^2 * derivative ℂ w.p = w.L := by
  rw [w.components.1]
  unfold L a B v
  linear_combination w.α*w.c*w.cp hp

theorem t1 (hp : w.p ≠ 0) : w.c^2 * derivative ℂ w.T = w.M := by
  rw [w.components.2]
  unfold M a B v
  linear_combination w.β*w.c*w.cp hp

private theorem second :
    derivative ℂ (derivative ℂ w.p) =
      (derivative ℂ w.α + w.α^2-w.β^2)*w.p - (derivative ℂ w.β+2*w.α*w.β)*w.T ∧
    derivative ℂ (derivative ℂ w.T) =
      (derivative ℂ w.α + w.α^2-w.β^2)*w.T + (derivative ℂ w.β+2*w.α*w.β)*w.p := by
  constructor
  · rw [w.components.1,map_sub,derivative_mul,derivative_mul,w.components.1,w.components.2]
    ring
  · rw [w.components.2,map_add,derivative_mul,derivative_mul,w.components.1,w.components.2]
    ring

theorem p2 (hp : w.p ≠ 0) : w.c^3 * derivative ℂ (derivative ℂ w.p) = w.P := by
  rw [w.second.1]
  unfold P H N e S a B v
  linear_combination (derivative ℂ w.α + w.α^2-w.β^2)*w.c^2*w.cp hp

theorem t2 (hp : w.p ≠ 0) : w.c^3 * derivative ℂ (derivative ℂ w.T) = w.U := by
  rw [w.second.2]
  unfold U H N e S a B v
  linear_combination (derivative ℂ w.β+2*w.α*w.β)*w.c^2*w.cp hp

private theorem cross :
    w.p * derivative ℂ (derivative ℂ w.T) - w.T * derivative ℂ (derivative ℂ w.p) =
      (derivative ℂ w.β+2*w.α*w.β)*w.G := by
  rw [w.second.1,w.second.2]
  linear_combination -(derivative ℂ w.β+2*w.α*w.β)*w.norm

private theorem third :
    w.T * derivative ℂ (derivative ℂ (derivative ℂ w.p)) -
      w.p * derivative ℂ (derivative ℂ (derivative ℂ w.T)) =
    -w.G * (derivative ℂ (derivative ℂ w.β) + 3*derivative ℂ w.α*w.β +
      3*w.α*derivative ℂ w.β + 3*w.α^2*w.β - w.β^3) := by
  have hd := congrArg (derivative ℂ) w.cross
  rw [map_sub,derivative_mul,derivative_mul,derivative_mul,w.dg,map_add,derivative_mul,
    derivative_mul,show derivative ℂ (2:Germ) = 0 by
      rw [← map_ofNat (algebraMap ℂ Germ) 2,LaurentSeries.algebraMap_apply,derivative_C]] at hd
  have he : derivative ℂ w.p * derivative ℂ (derivative ℂ w.T) -
      derivative ℂ w.T * derivative ℂ (derivative ℂ w.p) =
      w.G*(w.α*(derivative ℂ w.β+2*w.α*w.β) -
      w.β*(derivative ℂ w.α+w.α^2-w.β^2)) := by
    rw [w.second.1,w.second.2,w.components.1,w.components.2]
    linear_combination -(w.α*(derivative ℂ w.β+2*w.α*w.β) -
      w.β*(derivative ℂ w.α+w.α^2-w.β^2))*w.norm
  linear_combination -hd + he

theorem pivot (hp : w.p ≠ 0) :
    w.c^5 * (w.T * derivative ℂ (derivative ℂ (derivative ℂ w.p)) -
      w.p * derivative ℂ (derivative ℂ (derivative ℂ w.T))) =
    -(1+w.v^2) * (w.f+3*w.e*w.B+3*w.a*w.S+3*w.a^2*w.B-w.B^3) := by
  have he : w.c^2*w.G = 1+w.v^2 := by
    unfold v
    linear_combination w.c^2*w.norm + (w.c*w.p+1)*w.cp hp
  rw [w.third,← he]
  unfold f e B a S
  ring

end

end QS.ParticularAlg.Fast.Branch.Polar
