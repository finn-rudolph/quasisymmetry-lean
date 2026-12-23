module

public import QS.Proofs.AlgFastBranchVertical
public import QS.Proofs.AlgFastConicFinish
import QS.Proofs.AlgAngleAxis
import QS.Proofs.AlgIsotropicLimit
import QS.Proofs.AlgIsotropicRead
import QS.Proofs.AlgLargeTiltTest
import QS.Proofs.AlgVerticalLine
import QS.Proofs.AlgVerticalBeta
import QS.Proofs.AlgFixedVertical
import QS.Proofs.AlgStation
import QS.Proofs.AlgIsolatedParticular
import Mathlib.Tactic.NormNum

/-! Projective tests for the particular case, including two stationary leading terms. All the
exclusions except these leading terms use only the first three
pressure identities. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Pressure

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {v : Place (polar h).k (polar h).G}

/-- The degree-sixteen projective calculation and stationary
classification. The square-root cover of the weight-two coordinate
is used only for the calculation. -/
theorem principal_faces (h : Chart d J s) (v : Place (polar h).k (polar h).G) :
    Face (polar h) v := Conic20.faces h v

/-- Nonstationary A, with nonvanishing angular velocity. -/
theorem Angle.moving (f : FiniteFace (polar h) v) (g : Angle (polar h) v)
    (ht : ¬ v.Small (1+(polar h).v^2)) (hb : ¬ v.Small (polar h).B) : False := by
  -- The finite-chart dichotomy holds even without the conic equations.
  let _ := g
  exact (Conic20.finite_choice f).elim ht hb

/-- The two zero-velocity points of A with v²=1. -/
theorem Angle.axis (f : FiniteFace (polar h) v) (g : Angle (polar h) v)
    (ht : v.At ((polar h).v^2) 1) (hb : v.Small (polar h).B) : False :=
  Conic20.Axis.exclude f g ht hb

/-- Isotropic direction with both p and X present. -/
theorem Isotropic.tilt {u : Signed (polar h)} (f : FiniteFace (polar h) v)
    (g : Isotropic v u) (hx : ¬ v.Small (polar h).x) : False :=
  hx (g.limit f (QS.Isotropic.Check.rigid QS.Isotropic.Check.direct))

/-- Two successive leading systems at the isolated T direction. -/
theorem Isolated.exclude (g : Isolated (polar h) v) : False := Conic20.isolated g

/-- The initial place has unbounded norm at generic k. -/
theorem LargeTilt.exclude (g : LargeTilt (polar h) v) : False :=
  g.conditional (LargeTilt.prepared h g.hX) QS.LargeTilt.Inputs.signed
    QS.LargeTilt.Inputs.origin QS.LargeTilt.Inputs.endpoint

/-- Rank-four test on the moving vertical line. -/
theorem Vertical.line (g : Vertical (polar h) v (polar h).α) (j : ℂ) (hj : j^2 = -1)
    (hs : v.At (LaurentSeries.derivative ℂ (polar h).β/(polar h).α^2) (2*j))
    (hb : ¬ v.At ((polar h).β/(polar h).α) (-j)) : False := by
  let _ := hj
  exact Conic20.moving_vertical g (Conic20.nonfixed hs hb)

/-- Isolate the vertical y-axis over the place and restrict the
scaled derivation to its local ring. Here the other branches through
the axis must already be excluded by the moving and isotropic tests. -/
theorem Vertical.axis (g : Vertical (polar h) v (polar h).α) (j : ℂ) (hj : j^2 = -1)
    (hs : v.At (LaurentSeries.derivative ℂ (polar h).β/(polar h).α^2) (2*j))
    (hb : v.At ((polar h).β/(polar h).α) (-j)) :
    ∃ (A : Subalgebra ℂ Germ) (_ : IsNoetherianRing A), Nonempty (VerticalAxis (polar h) v A) := by
  let _ := hs
  apply Conic20.Fixed.axis g
  · intro h₀
    have e := neg_eq_zero.mp (hb.zero h₀)
    rw [e] at hj
    norm_num at hj
  intro w u f i
  by_contra hx
  exact i.tilt f hx

/-- The rates of 1/G and 1/α have opposite signs at the fixed point. -/
theorem Vertical.fixed (g : Vertical (polar h) v (polar h).α) (j : ℂ) (hj : j^2 = -1)
    (hs : v.At (LaurentSeries.derivative ℂ (polar h).β/(polar h).α^2) (2*j))
    (hb : v.At ((polar h).β/(polar h).α) (-j)) : False := by
  obtain ⟨A,hA,⟨a⟩⟩ := g.axis j hj hs hb
  exact a.exclude g.nonzero

/-- The cyclic leading equations at the pure beta direction. -/
theorem Vertical.beta (g : Vertical (polar h) v (polar h).β)
    (ha : v.Small ((polar h).α/(polar h).β)) : False := Conic20.BetaChart.exclude g ha

/-- Weight-seven evaluations and the corresponding principal
derivative, with λ=2/3. -/
theorem Station.first (f : FiniteFace (polar h) v) (g : Station (polar h) v 0 (2/3) (-145/117)) :
    Leading (polar h) v (residual d s) (2/3) (-4096*(1+ -145/117)/243) := by
  have he := Station.comparison 0 (2/3) (-145/117) (-4096*(1+ -145/117)/243) f
    (by push_cast; exact g) (fun z _ => by constructor <;> norm_num) Station.checks.2.2.2.1
  push_cast at he
  exact he

/-- Weight-seven evaluations and the corresponding principal
derivative, with λ=1. -/
theorem Station.second (f : FiniteFace (polar h) v) (g : Station (polar h) v 1 1 0) :
    Leading (polar h) v (residual d s) 1 (-36*0^2-420*0-384) := by
  have he := Station.comparison 1 1 0 (-384) f (by push_cast; exact g) (fun z hz => by
    rw [Rat.cast_zero] at hz
    have hzero := sq_eq_zero_iff.mp hz
    constructor <;> norm_num [hzero]) Station.checks.2.2.2.2
  norm_num at he ⊢
  exact he

end

end QS.ParticularAlg.Fast.Branch
