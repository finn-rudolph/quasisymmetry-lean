module

public import QS.Proofs.FlatFrontierShearBound
public import QS.Proofs.FlatFrontierDynamics
public import QS.Proofs.FlatFrontierSample
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The actual scaled fields and the correcting phase used on one
meridian. The slow variable is Xh + A Xs, scaled by the fifth power of λ. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FrontierShell FrontierMarked
  FrontierSeq
open scoped ContDiff

noncomputable section

def slow (d : FlatCollar) (G : E3 → E3) (n : ℤ) (y : Plane) :=
  let s := fun z => modeRoot n ^ 3 * d.obsU G n z 4
  (chartX (d.sourceMode G n) y + d.A y.1 * chartX s y) / modeRoot n ^ 5

def orbit (d : FlatCollar) (G : E3 → E3) (S : Plane → ℝ) (n : ℤ) (x : ℝ) : Path where
  U m := d.obsU G n (x,m)
  V m := chartX (d.obsU G n) (x,m)
  W m := slow d G n (x,m)
  R m := chartX (slow d G n) (x,m)
  a m := -(n : ℝ) * twist d (x,m)
  c m := -(n : ℝ) * chartX (twist d) (x,m)
  g m := (n : ℝ) * chartX S (x,m)

end

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} {S : Plane → ℝ}

include hv

theorem orbit_regular {n : ℤ} {K x : ℝ} (hn : n ≠ 0) (hK : 1 ≤ K)
    (hk : ∀ m : ℝ, 1 ≤ K * |shear d S (x,m)|)
    (hε : 0 < ε) (hle : ε ≤ d.ε) (hx : x ∈ Icc 0 ε) (hS : Lift ε d.L S)
    (hU : SmoothPeriod ε d.L (d.obsU G n)) (hW : SmoothPeriod ε d.L (slow d G n)) :
    Regular (orbit d G S n x) d.L K ‖modeRoot n‖ := by
  have ht := twist_period hv hε hle
  have hg := (hS.X hε).along hx
  refine ⟨hv.length,root_ge hn,hK,hU.along hx,hW.along hx,(hU.lift.X hε).along hx,
    (hW.lift.X hε).along hx,continuous_const.mul (ht.along hx).continuous,hg.const_mul _,
    hW.at_level hx,(hW.lift.X hε).at_level hx,fun t => ?_,fun t => ?_⟩
  · exact congrArg ((n:ℝ) * ·) ((hS.X hε).at_level hx t)
  · change ‖modeRoot n‖ ^ 2 ≤ K * |-(n:ℝ) * chartX (twist d) (x,t) +
      deriv (fun m => (n:ℝ) * chartX S (x,m)) t|
    rw [deriv_const_mul_field, norm_root, Real.sq_sqrt (abs_nonneg _),
      show -(n:ℝ) * chartX (twist d) (x,t) +
        n * deriv (fun m => chartX S (x,m)) t = n * shear d S (x,t) by
        unfold shear dm; ring,abs_mul,mul_left_comm]
    exact le_mul_of_one_le_right (abs_nonneg _) (hk t)

end QS.FrontierOrbit
