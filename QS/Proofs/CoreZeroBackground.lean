module

public import QS.Proofs.CoreZeroFit
public import QS.Proofs.CoreZeroShell
public import QS.Proofs.CoreVariationCore
public import QS.Proofs.CoreVariationSeventh
public import QS.Proofs.CoreVariationBound
public import QS.Statements.PrimitiveRanks
public import QS.Statements.SingularDefectBounds
public import QS.Statements.AngularDefect

/-! Data for the no-shell argument. The domain W of the fit can be shrunk independently of the
domain of the variations. -/

@[expose] public section

namespace QS.CoreZero

open Set CoreVariation
open scoped ContDiff

/-- Data before the local rotation argument, exactly as in `ZeroHessianRotation`. -/
structure Background where
  U : Set E3
  Γ : Set E3
  B : E3 → E3
  p : E3 → ℝ
  s : E3 → ℝ
  I : Set ℝ
  Φ : ℝ → E3 → E3
  K : E3 → E3
  Ψ : E3 → ℝ
  A : ℝ → ℝ
  a : ℝ → ℝ
  F₀ : ℝ
  A₀ : ℝ
  Ψ₀ : ℝ
  o : E3
  e : E3
  r : ℝ
  fill : IsAngularFilling U Γ B p s I
  core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀
  circle : IsAxisCircle Γ o e r
  flat : MatchesRotationToAllOrders Γ K o e
  rank : ∀ x ∈ Γ, primitiveRank Ψ x = 0

namespace Background

variable (b : Background)

noncomputable def region := b.U ∩ angularPairing b.B b.K ⁻¹' Ioi 0

/-- The pressure rows of `CoreVariation` with the orbit fit made at z, a parameter
throughout the spatial equations. -/
def Rows (z : E3) : Prop :=
  let U := varU b.B b.K (fitOrigin b.K z) (fitAxis b.K z)
  let V := varV b.B (fitOrigin b.K z) (fitAxis b.K z)
  let u := varu b.B b.K b.p (fitOrigin b.K z) (fitAxis b.K z)
  let d := vard b.B b.K b.p (fitOrigin b.K z) (fitAxis b.K z)
  (∀ x ∈ b.region,
    inner ℝ (b.B x) (U x) = 0 ∧
    inner ℝ (b.B x) (V x) = -fderiv ℝ (strengthSq b.B) x (U x) / 2 ∧
    fderiv ℝ U x (b.B x) = fderiv ℝ b.B x (U x) + V x -
      (u x / angularPairing b.B b.K x) • b.K x ∧
    fderiv ℝ V x (b.B x) = -fderiv ℝ b.B x (V x) - gradient u x ∧
    angularPairing b.B b.K x * divergence U x =
      inner ℝ (b.K x) (V x) + fderiv ℝ (angularPairing b.B b.K) x (U x) -
        lieMagneticForm b.B b.K x (U x) ∧
    divergence V x = 0 ∧ lap u x + 2 * strainTrace b.B V x = 0) ∧
  IsLinOrder b.region 1 U V (fun x => lap d x - 4 * strainHess b.B u x) ∧
  IsOrderMod b.region U V u (lhs6 b.B b.p U V d) ∧
  IsLinOrder b.region 2 U V (fun x => 4 * ∑ m : Fin 3,
    pd m (totalPressure b.B b.p) x * pd m (strainHess b.B u) x)

theorem rows (z : E3) : b.Rows z := by
  have h : Setting b.region b.B b.K b.p := setting_of_coreData b.fill b.core
  let c := fitOrigin b.K z
  let n := fitAxis b.K z
  exact ⟨fun _ hx => ⟨h.inner_field_varU c n hx, h.inner_field_varV c n hx,
    h.fderiv_varU_field c n hx, h.fderiv_varV_field c n hx,
    h.pairing_mul_divergence_varU c n hx, h.divergence_varV c n hx, h.row4 c n hx⟩,
    h.row5 c n, h.row6 c n, h.row7 c n⟩

/-- No sign choice for Ψ and no nonzero pressure or speed premise. -/
structure Ready (W : Set E3) : Prop where
  open_fit : IsOpen W
  around : b.Γ ⊆ W
  within : W ⊆ b.region
  axis : ContDiffOn ℝ ∞ (fitAxis b.K) W
  origin : ContDiffOn ℝ ∞ (fitOrigin b.K) W
  fit : ∀ x ∈ W, Fitted b.K x (fitOrigin b.K x) (fitAxis b.K x)
  exact_fit : ∀ x ∈ b.Γ, fitAxis b.K x = b.e ∧ fitOrigin b.K x = b.o
  setting : Setting b.region b.B b.K b.p
  variation : ∀ x, b.Rows x
  identity : HasAngularIdentities b.U b.B b.p b.Φ b.K b.Ψ
  squeeze : HasCoreEstimates b.U b.Γ b.B b.p b.s b.I b.Φ b.K b.Ψ b.a
  zero : HasZeroRankData b.U b.Γ b.B b.p b.K b.Ψ
  singular : ∀ x ∈ b.Γ, HasRelativeDefectBounds b.U b.B b.Φ b.Ψ x ∧
    HasNilpotentProjection b.U b.B b.Φ b.K b.Ψ x

theorem exists_ready (ranks : PrimitiveRanks) (defect : AngularDefect)
    (singular : SingularDefectBounds) : ∃ W, b.Ready W := by
  have h := b.fill
  have c := b.core
  have hS : Setting b.region b.B b.K b.p := setting_of_coreData h c
  obtain ⟨W, op, sub, inc, ax, org, ok, exactFit⟩ :=
    fit_near_core hS.isOpen hS.generator_smooth (core_subset_positive h c) b.circle b.flat
  obtain ⟨_, est, d, _, sig, hzero, _⟩ := ranks _ _ _ _ _ _ h _ _ _ _ _ _ _ _ c
  obtain ⟨γ, _, _, image, _⟩ := h.axis.2
  have hx : γ 0 ∈ b.Γ := image ▸ mem_range_self 0
  have hd := (sig.rank _ hx).symm.trans (b.rank _ hx)
  refine ⟨W, op, sub, inc, ax, org, ok, exactFit, hS, b.rows,
    (defect.2 _ _ _ _ _ _ h _ _ _ _ _ c.extended).1, est, hzero hd, ?_⟩
  intro x hΓ
  exact (singular _ _ _ _ _ _ h _ _ _ _ _ c.extended).2 x (h.axis.1 hΓ)
    (c.critical x hΓ) (by rw [b.rank x hΓ]; decide)

/-- The case with no zero-speed shell after shrinking to positive pairing. -/
structure NoShell (t : ℝ) : Prop where
  label : t ∈ b.I
  positive : ∀ v ∈ b.I, v < t → 0 < b.A v
  none : ¬ Shell b.U b.Γ b.s b.I b.K t
  dense : ∀ D, IsBandInterval (b.I ∩ Iio t) D → ∃ v ∈ D, b.a v ≠ 0

end Background

end QS.CoreZero
