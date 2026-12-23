module

public import QS.Proofs.FillingExampleSolid
public import QS.Proofs.FillingExampleVaryingChart
public import QS.Defs.Marking
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Both explicit fillings of `statements/AngularRigidity.md`, Witnesses, assembled:
`isAngularFilling_resonant` and `isAngularFilling_varying`, with the preferred resonant chart on
each level. -/

@[expose] public section

namespace QS.FillingExample

open Real

/-- On each level, the preferred resonant representation with `X_φ = q B`. -/
theorem resonant_leaf {t : ℝ} (ht : t ∈ I) :
    ∃ (X : ℝ × ℝ → E3) (b : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf (U \ Γ) s t) resonant s X 1 0 b ∧
      IsPreferredMarking resonant 0 north 1 X ∧
      ∀ u : ℝ × ℝ, fderiv ℝ X u (0, 1) = q (X u) • resonant (X u) := by
  obtain ⟨h0, h1⟩ := sqrt_bounds ht
  rw [leaf_sqrt ht]
  exact ⟨resChart √t, resStrength √t, ⟨isJointChart_res h0 h1, hasPrimitivePhase_res h0 h1⟩,
    isPreferredMarking_res h0 h1, fderiv_res_snd h0 h1⟩

/-- On each level, a primitive representation of the varying field with phase `(1, 0)`. -/
theorem varying_leaf {t : ℝ} (ht : t ∈ I) :
    ∃ (X : ℝ × ℝ → E3) (b : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf (U \ Γ) s t) varying s X 1 0 b := by
  obtain ⟨h0, h1⟩ := sqrt_bounds ht
  rw [leaf_sqrt ht]
  exact ⟨varChart √t, varStrength √t, isJointChart_var h0 h1, hasPrimitivePhase_var h0 h1⟩

theorem isEquilibrium_resonant (p₀ : ℝ) : IsEquilibrium U resonant (fun _ => p₀) where
  isOpen := isOpen_U
  field_smooth := contDiffOn_resonant.of_le le_top
  pressure_smooth := contDiffOn_const
  nonzero := fun _ hx => resonant_ne_zero hx
  solenoidal := fun _ hx => divergence_resonant hx
  balance := fun x hx => by
    rw [curl_resonant hx, cross_zero_left]
    exact (gradient_const x p₀).symm

theorem isRegularLabel_resonant (p₀ : ℝ) :
    IsRegularLabel (U \ Γ) resonant (fun _ => p₀) s I where
  isOpen := isOpen_UΓ
  interval_open := isOpen_Ioo
  interval_connected := Set.ordConnected_Ioo
  interval_nonempty := ⟨1 / 8, by norm_num, by norm_num⟩
  image_eq := image_s
  smooth := (contDiff_s _).contDiffOn
  regular := fun _ hx => grad_s_ne_zero hx
  tangent := fun x _ => resonant_tangent x
  compact := fun _ ht => isCompact_leaf ht
  connected := fun _ ht => isConnected_leaf ht
  pressure := fun _ _ _ _ _ _ => rfl

theorem isAngularFilling_resonant (p₀ : ℝ) :
    IsAngularFilling U Γ resonant (fun _ => p₀) s I where
  solid := isOpenSolidTorus_U
  equilibrium := isEquilibrium_resonant p₀
  axis := isMagneticAxis_of fun t => by rw [resonant_frame one_ne_zero, inv_one]
  label := isRegularLabel_resonant p₀
  enclosed := fun _ ht => enclosed ht
  shrinking := shrinking
  angular := fun _ ht => by
    obtain ⟨X, b, h, -, -⟩ := resonant_leaf ht
    exact ⟨X, 1, 0, b, h⟩

theorem isEquilibrium_varying (p₀ : ℝ) : IsEquilibrium U varying (pressure p₀) where
  isOpen := isOpen_U
  field_smooth := contDiffOn_varying.of_le le_top
  pressure_smooth := (contDiff_pressure p₀).contDiffOn.of_le le_top
  nonzero := fun _ hx => varying_ne_zero hx
  solenoidal := fun _ hx => divergence_varying hx
  balance := fun _ hx => varying_balance p₀ hx

theorem isRegularLabel_varying (p₀ : ℝ) :
    IsRegularLabel (U \ Γ) varying (pressure p₀) s I where
  isOpen := isOpen_UΓ
  interval_open := isOpen_Ioo
  interval_connected := Set.ordConnected_Ioo
  interval_nonempty := ⟨1 / 8, by norm_num, by norm_num⟩
  image_eq := image_s
  smooth := (contDiff_s _).contDiffOn
  regular := fun _ hx => grad_s_ne_zero hx
  tangent := fun x _ => varying_tangent x
  compact := fun _ ht => isCompact_leaf ht
  connected := fun _ ht => isConnected_leaf ht
  pressure := fun _ _ x hx y hy => by
    show p₀ - 10 * s x = p₀ - 10 * s y
    rw [hx.2, hy.2]

theorem isAngularFilling_varying (p₀ : ℝ) :
    IsAngularFilling U Γ varying (pressure p₀) s I where
  solid := isOpenSolidTorus_U
  equilibrium := isEquilibrium_varying p₀
  axis := isMagneticAxis_of fun t => by rw [varying_frame one_ne_zero]; norm_num
  label := isRegularLabel_varying p₀
  enclosed := fun _ ht => enclosed ht
  shrinking := shrinking
  angular := fun _ ht => by
    obtain ⟨X, b, h⟩ := varying_leaf ht
    exact ⟨X, 1, 0, b, h⟩

end QS.FillingExample
