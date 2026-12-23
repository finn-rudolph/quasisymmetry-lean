module

public import QS.Defs.OrbitDisk
public import QS.Defs.Filling
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.AngularDefectFlow
import QS.Proofs.CoreActionDense
import QS.Proofs.CoreActionSlice
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The Hamiltonian projection in an orbit product at any critical point
of an extended action, and shrinking of the transverse disk.

Compared with `PrimitiveRankProjection` at a point of the axis, we replace the invariances of
`HasCoreData` by `CoreAction.*_invariant_solid` (density of `U \ Γ`) and the core value
`q(0) = 1/A₀` by `Z(0) = 0` at any critical point: there `B × K = ∇Ψ = 0`, so `B/F` is a multiple
of `K = ∂_v X`. In the orbit product `(q, Z) = DX(0,z)⁻¹ (B/F)(X(0,z))` and
`j = F ⟨K, X₁ × X₂⟩` at longitude zero. -/

public section

namespace QS.SingularDefect

open scoped ContDiff
open Set Filter Topology

theorem isOpen_orbitDisk : IsOpen orbitDisk :=
  isOpen_lt (by fun_prop) continuous_const

/-! ### Linear algebra in three dimensions -/

theorem isInvertible_of_bijective {f : (ℝ × ℝ × ℝ) →L[ℝ] E3} (hf : Function.Bijective f) :
    f.IsInvertible :=
  ⟨(LinearEquiv.ofBijective (f : (ℝ × ℝ × ℝ) →ₗ[ℝ] E3) hf).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

theorem apply_triple (L : (ℝ × ℝ × ℝ) →L[ℝ] E3) (u : ℝ × ℝ × ℝ) :
    L u = u.1 • L (1, 0, 0) + u.2.1 • L (0, 1, 0) + u.2.2 • L (0, 0, 1) := by
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  obtain ⟨a, b, c⟩ := u
  simp [Prod.smul_mk, Prod.mk_add_mk]

/-- The frame of a linear isomorphism has nonzero triple product. -/
theorem triple_ne_zero {L : (ℝ × ℝ × ℝ) →L[ℝ] E3} (hL : Function.Bijective L) :
    inner ℝ (L (1, 0, 0)) (cross (L (0, 1, 0)) (L (0, 0, 1))) ≠ 0 := by
  set a := L (1, 0, 0) with ha
  set b := L (0, 1, 0) with hb
  set c := L (0, 0, 1) with hc
  intro h
  have hn : cross b c = 0 := by
    obtain ⟨u, hu⟩ := hL.2 (cross b c)
    have h1 : inner ℝ (cross b c) (L u) = 0 := by
      rw [apply_triple L u, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_comm, h,
        inner_cross_self_left, inner_cross_self_right]
      simp
    rw [hu] at h1
    exact inner_self_eq_zero.1 h1
  have hb0 : b ≠ 0 := by
    intro hb0
    have h2 : L (0, 1, 0) = L 0 := by rw [map_zero]; exact hb0
    have := hL.1 h2
    simp at this
  have hbb : inner ℝ b b ≠ 0 := fun h0 => hb0 (inner_self_eq_zero.1 h0)
  have hpar : inner ℝ b c • b = inner ℝ b b • c := by
    have h3 := cross_cross_eq b b c
    rw [hn, cross_zero_right] at h3
    exact (sub_eq_zero.1 h3.symm)
  set μ := inner ℝ b c / inner ℝ b b
  have hcμ : c = μ • b := by
    have : c = (inner ℝ b b)⁻¹ • (inner ℝ b b • c) := by
      rw [smul_smul, inv_mul_cancel₀ hbb, one_smul]
    rw [this, ← hpar, smul_smul]
    simp [μ, div_eq_inv_mul]
  have h4 : L (0, -μ, 1) = L 0 := by
    rw [apply_triple L, map_zero]
    simp only [zero_smul, zero_add, one_smul]
    rw [← hb, ← hc, hcμ, neg_smul, neg_add_cancel]
  have := hL.1 h4
  simp at this

/-- The triple product scales by the determinant. -/
theorem triple_map (P : E3 →L[ℝ] E3) (a b c : E3) :
    inner ℝ (P a) (cross (P b) (P c)) = LinearMap.det P.toLinearMap * inner ℝ a (cross b c) := by
  have hdet : LinearMap.det P.toLinearMap =
      Matrix.det (Matrix.of fun i j : Fin 3 => P (EuclideanSpace.single j 1) i) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    congr 1
  rw [hdet, Matrix.det_fin_three]
  simp only [Matrix.of_apply, inner_eq_coords, cross_coord0, cross_coord1, cross_coord2]
  rw [E3.endo_apply_eq P a 0, E3.endo_apply_eq P a 1, E3.endo_apply_eq P a 2,
    E3.endo_apply_eq P b 0, E3.endo_apply_eq P b 1, E3.endo_apply_eq P b 2,
    E3.endo_apply_eq P c 0, E3.endo_apply_eq P c 1, E3.endo_apply_eq P c 2]
  ring

/-- The Hamiltonian identity in a frame `e₀ = K, e₁, e₂` with `Y = c₀e₀ + c₁e₁ + c₂e₂`. -/
theorem hamiltonian_identity (f c₀ c₁ c₂ w₁ w₂ : ℝ) (e₀ e₁ e₂ : E3) :
    f * inner ℝ e₀ (cross e₁ e₂) * (c₁ * w₂ - c₂ * w₁) =
      -inner ℝ (cross (f • (c₀ • e₀ + c₁ • e₁ + c₂ • e₂)) e₀)
        ((0 : ℝ) • e₀ + w₁ • e₁ + w₂ • e₂) := by
  simp only [inner_eq_coords, cross_coord0, cross_coord1, cross_coord2, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### Fields on the solid -/

section Fields

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

theorem strengthSq_ne_zero (hF : IsAngularFilling U Γ B p s I) {y : E3} (hy : y ∈ U) :
    strengthSq B y ≠ 0 := by
  unfold strengthSq
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.equilibrium.nonzero y hy))

theorem contDiffOn_strengthSq (hF : IsAngularFilling U Γ B p s I) :
    ContDiffOn ℝ ∞ (strengthSq B) U :=
  ContDiffOn.norm_sq ℝ hF.equilibrium.field_smooth

theorem contDiffOn_boozerField (hF : IsAngularFilling U Γ B p s I) :
    ContDiffOn ℝ ∞ (boozerField B) U :=
  ((contDiffOn_strengthSq hF).inv fun _ hy => strengthSq_ne_zero hF hy).smul
    hF.equilibrium.field_smooth

theorem field_eq_smul_boozer (hF : IsAngularFilling U Γ B p s I) {y : E3} (hy : y ∈ U) :
    B y = strengthSq B y • boozerField B y := by
  unfold boozerField
  rw [smul_smul, mul_inv_cancel₀ (strengthSq_ne_zero hF hy), one_smul]

theorem boozerField_ne_zero (hF : IsAngularFilling U Γ B p s I) {y : E3} (hy : y ∈ U) :
    boozerField B y ≠ 0 := by
  intro h
  have := field_eq_smul_boozer hF hy
  rw [h, smul_zero] at this
  exact hF.equilibrium.nonzero y hy this

theorem boozer_invariant (hF : IsAngularFilling U Γ B p s I)
    (hX : IsExtendedAngularAction U Γ B s I Φ K Ψ A a) {y : E3} (hy : y ∈ U) (v : ℝ) :
    fderiv ℝ (Φ v) y (boozerField B y) = boozerField B (Φ v y) := by
  unfold boozerField
  rw [map_smul, CoreAction.field_invariant_solid hF hX.regular hX.action y hy v,
    CoreAction.strength_invariant_solid hF hX.regular hX.action y hy v]

/-- The primitive is constant on the orbits of the action, since `dΨ(K) = ⟨B × K, K⟩ = 0`. -/
theorem primitive_invariant (hF : IsAngularFilling U Γ B p s I)
    (hX : IsExtendedAngularAction U Γ B s I Φ K Ψ A a) {y : E3} (hy : y ∈ U) (v : ℝ) :
    Ψ (Φ v y) = Ψ y := by
  have hU : IsOpen U := hF.equilibrium.isOpen
  have hΦ : IsFreeCircleAction U Φ K := hX.action
  have hd : ∀ t, HasDerivAt (fun t => Ψ (Φ t y)) 0 t := by
    intro t
    have hmem := hΦ.mem hy t
    have hΨd : DifferentiableAt ℝ Ψ (Φ t y) :=
      (hX.primitive.smooth.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
    have := hΦ.hasDerivAt_comp hy hΨd
    rwa [fderiv_eq_inner_gradient, hX.primitive.gradient_eq _ hmem,
      inner_cross_self_right] at this
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) v 0
  simpa [hΦ.zero y hy] using this

/-- At a critical point `B/F` is a multiple of `K`: `B × K = ∇Ψ = 0` and `K ≠ 0`. -/
theorem boozer_eq_smul_of_critical (hF : IsAngularFilling U Γ B p s I)
    (hX : IsExtendedAngularAction U Γ B s I Φ K Ψ A a) {x : E3} (hx : x ∈ U)
    (hcrit : fderiv ℝ Ψ x = 0) :
    ∃ c : ℝ, boozerField B x = c • K x := by
  have hg : cross (B x) (K x) = 0 := by
    rw [← hX.primitive.gradient_eq x hx]
    have : ∀ w, inner ℝ (gradient Ψ x) w = 0 := fun w => by
      rw [← fderiv_eq_inner_gradient, hcrit]; rfl
    exact inner_self_eq_zero.1 (this _)
  have hK : K x ≠ 0 := hX.action.nonzero x hx
  have hKK : inner ℝ (K x) (K x) ≠ 0 := fun h0 => hK (inner_self_eq_zero.1 h0)
  have h3 := cross_cross_eq (K x) (B x) (K x)
  rw [hg, cross_zero_right] at h3
  have hB : B x = (inner ℝ (K x) (B x) / inner ℝ (K x) (K x)) • K x := by
    have h4 : inner ℝ (K x) (K x) • B x = inner ℝ (K x) (B x) • K x := sub_eq_zero.1 h3.symm
    rw [div_eq_inv_mul, ← smul_smul, ← h4, smul_smul, inv_mul_cancel₀ hKK, one_smul]
  refine ⟨(strengthSq B x)⁻¹ * (inner ℝ (K x) (B x) / inner ℝ (K x) (K x)), ?_⟩
  unfold boozerField
  conv_lhs => rw [hB]
  rw [smul_smul]

end Fields

/-! ### Orbit products -/

section Product

variable {U : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {x : E3} {X : ℝ × ℝ × ℝ → E3}

theorem product_mem (hX : IsOrbitProduct U Φ x X) {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) :
    X u ∈ U :=
  hX.subset (mem_image_of_mem X hu)

theorem product_differentiableAt (hX : IsOrbitProduct U Φ x X) {u : ℝ × ℝ × ℝ}
    (hu : u ∈ solidCover) : DifferentiableAt ℝ X u :=
  (hX.smooth.contDiffAt (CoreAction.isOpen_solidCover.mem_nhds hu)).differentiableAt (by simp)

theorem product_shift (hX : IsOrbitProduct U Φ x X) {z : ℝ × ℝ} (hz : z ∈ orbitDisk) (v : ℝ) :
    X (v, z) = Φ v (X (0, z)) := by
  have := hX.equivariant z hz 0 v
  rwa [zero_add] at this

/-- The longitude derivative of an orbit product is the generator. -/
theorem product_fderiv_time (hX : IsOrbitProduct U Φ x X) (hΦ : IsFreeCircleAction U Φ K)
    {z : ℝ × ℝ} (hz : z ∈ orbitDisk) (v : ℝ) :
    fderiv ℝ X (v, z) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = K (X (v, z)) := by
  have hu : ((v, z) : ℝ × ℝ × ℝ) ∈ solidCover := hz
  have hy : X (v, z) ∈ U := product_mem hX hu
  have h1 : HasDerivAt (fun t : ℝ => X (v + t, z))
      (fderiv ℝ X (v, z) ((1 : ℝ), (0 : ℝ × ℝ))) 0 := by
    have hin : HasDerivAt (fun t : ℝ => ((v + t, z) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ × ℝ)) 0 :=
      ((hasDerivAt_id 0).const_add v).prodMk (hasDerivAt_const 0 z)
    have := (product_differentiableAt hX hu).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hin
      (by simp)
    exact this
  have h2 : HasDerivAt (fun t : ℝ => X (v + t, z)) (K (X (v, z))) 0 := by
    have := hΦ.velocity (X (v, z)) hy 0
    rw [hΦ.zero _ hy] at this
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hX.equivariant z hz v t)
  exact h1.unique h2

/-- The derivative of an orbit product at longitude `v` is that at longitude zero moved by
the action. -/
theorem product_fderiv_shift (hX : IsOrbitProduct U Φ x X) (hΦ : IsFreeCircleAction U Φ K)
    (hU : IsOpen U) {z : ℝ × ℝ} (hz : z ∈ orbitDisk) (v : ℝ) :
    fderiv ℝ X (v, z) = (fderiv ℝ (Φ v) (X (0, z))).comp (fderiv ℝ X (0, z)) := by
  have h0 : ((0, z) : ℝ × ℝ × ℝ) ∈ solidCover := hz
  have heq : (fun u : ℝ × ℝ × ℝ => X (u + ((v, 0) : ℝ × ℝ × ℝ))) =ᶠ[nhds ((0, z) : ℝ × ℝ × ℝ)]
      (Φ v ∘ X) := by
    filter_upwards [CoreAction.isOpen_solidCover.mem_nhds h0] with u hu
    have hu' : u + ((v, 0) : ℝ × ℝ × ℝ) = (u.1 + v, u.2) := by
      ext <;> simp
    rw [Function.comp_apply, hu', hX.equivariant u.2 hu u.1 v]
  have h1 : fderiv ℝ (fun u : ℝ × ℝ × ℝ => X (u + ((v, 0) : ℝ × ℝ × ℝ))) (0, z) =
      fderiv ℝ X (v, z) := by
    rw [fderiv_comp_add_right]; simp
  rw [← h1, heq.fderiv_eq, fderiv_comp _ (hΦ.differentiableAt_slice hU (product_mem hX h0) v)
    (product_differentiableAt hX h0)]

end Product

/-! ### The projection -/

section Projection

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
  {x : E3} {X : ℝ × ℝ × ℝ → E3}

/-- The density at any longitude is the density of the frame at longitude zero. -/
theorem density_eq (hF : IsAngularFilling U Γ B p s I)
    (hX : IsExtendedAngularAction U Γ B s I Φ K Ψ A a) (hXp : IsOrbitProduct U Φ x X)
    {z : ℝ × ℝ} (hz : z ∈ orbitDisk) (v : ℝ) :
    quotientDensity B K X (v, z) = strengthSq B (X (0, z)) *
      inner ℝ (fderiv ℝ X (0, z) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (cross (fderiv ℝ X (0, z) ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
          (fderiv ℝ X (0, z) ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) := by
  have hU : IsOpen U := hF.equilibrium.isOpen
  have hΦ : IsFreeCircleAction U Φ K := hX.action
  have h0 : X (0, z) ∈ U := product_mem hXp (u := (0, z)) hz
  unfold quotientDensity
  rw [← product_fderiv_time hXp hΦ hz v, product_fderiv_shift hXp hΦ hU hz v]
  simp only [ContinuousLinearMap.comp_apply]
  rw [triple_map, CoreAction.volume_invariant_solid hF hX.regular hX.action _ h0 v, one_mul,
    product_shift hXp hz v, CoreAction.strength_invariant_solid hF hX.regular hX.action _ h0 v]

/-- **The Hamiltonian projection** in any orbit product at a critical point. -/
theorem hamiltonianProjection_of (hF : IsAngularFilling U Γ B p s I)
    (hX : IsExtendedAngularAction U Γ B s I Φ K Ψ A a) (hx : x ∈ U)
    (hcrit : fderiv ℝ Ψ x = 0) (hXp : IsOrbitProduct U Φ x X) :
    ∃ (q j : ℝ × ℝ → ℝ) (Z : ℝ × ℝ → ℝ × ℝ), HasHamiltonianProjection B K Ψ X q j Z := by
  have hU : IsOpen U := hF.equilibrium.isOpen
  have hΦ : IsFreeCircleAction U Φ K := hX.action
  set L : ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] E3 := fun z => fderiv ℝ X (0, z) with hL
  set w : ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (L z).inverse (boozerField B (X (0, z))) with hw
  have hinv : ∀ z ∈ orbitDisk, (L z).IsInvertible := fun z hz =>
    isInvertible_of_bijective (hXp.bijective_deriv (0, z) hz)
  have hLw : ∀ z ∈ orbitDisk, L z (w z) = boozerField B (X (0, z)) := fun z hz =>
    (hinv z hz).self_apply_inverse _
  have hX0 : ∀ z ∈ orbitDisk, X (0, z) ∈ U := fun z hz => product_mem hXp (u := (0, z)) hz
  -- smoothness
  have hsec : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ((0 : ℝ), z)) orbitDisk :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hsecM : MapsTo (fun z : ℝ × ℝ => ((0 : ℝ), z)) orbitDisk solidCover := fun z hz => hz
  have hLs : ContDiffOn ℝ ∞ L orbitDisk :=
    (hXp.smooth.fderiv_of_isOpen CoreAction.isOpen_solidCover (by simp)).comp hsec hsecM
  have hXs : ContDiffOn ℝ ∞ (fun z => X (0, z)) orbitDisk := hXp.smooth.comp hsec hsecM
  have hYs : ContDiffOn ℝ ∞ (fun z => boozerField B (X (0, z))) orbitDisk :=
    (contDiffOn_boozerField hF).comp hXs hX0
  have hinvs : ContDiffOn ℝ ∞ (fun z => (L z).inverse) orbitDisk := by
    intro z hz
    exact ((hinv z hz).contDiffAt_map_inverse.comp z
      (hLs.contDiffAt (isOpen_orbitDisk.mem_nhds hz))).contDiffWithinAt
  have hws : ContDiffOn ℝ ∞ w orbitDisk := hinvs.clm_apply hYs
  -- the center
  have h00 : ((0 : ℝ × ℝ)) ∈ orbitDisk := by simp [orbitDisk]
  have hbase : X (0, 0) = x := hXp.base
  obtain ⟨c, hc⟩ := boozer_eq_smul_of_critical hF hX hx hcrit
  have hw0 : w 0 = (c, 0, 0) := by
    have hK : L 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = K x := by
      rw [← hbase]; exact product_fderiv_time hXp hΦ h00 0
    have : L 0 (c, 0, 0) = boozerField B (X (0, 0)) := by
      rw [hbase, hc, ← hK, ← map_smul]
      simp
    rw [hw]
    simp only
    rw [← this, (hinv 0 h00).inverse_apply_self]
  refine ⟨fun z => (w z).1, fun z => quotientDensity B K X (0, z), fun z => (w z).2,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact contDiff_fst.comp_contDiffOn hws
  · show ContDiffOn ℝ ∞ (fun z => quotientDensity B K X (0, z)) orbitDisk
    unfold quotientDensity
    exact ((contDiffOn_strengthSq hF).comp hXs hX0).mul
      (ContDiffOn.inner ℝ (hΦ.generator_smooth.comp hXs hX0)
        (contDiffOn_cross (hLs.clm_apply contDiffOn_const) (hLs.clm_apply contDiffOn_const)))
  · exact contDiff_snd.comp_contDiffOn hws
  · show (w (0, 0)).2 = 0
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, hw0]
    rfl
  · intro z hz
    rw [density_eq hF hX hXp hz 0]
    exact mul_ne_zero (strengthSq_ne_zero hF (hX0 z hz))
      (triple_ne_zero (hXp.bijective_deriv (0, z) hz))
  · intro z hz v
    rw [product_fderiv_shift hXp hΦ hU hz v, ContinuousLinearMap.comp_apply]
    change boozerField B (X (v, z)) = fderiv ℝ (Φ v) (X (0, z)) (L z (w z))
    rw [hLw z hz, boozer_invariant hF hX (hX0 z hz) v, product_shift hXp hz v]
  · intro z hz v
    rw [diskPrimitive, product_shift hXp hz v, primitive_invariant hF hX (hX0 z hz) v]
  · intro z hz v
    rw [density_eq hF hX hXp hz 0, density_eq hF hX hXp hz v]
  · intro z hz u
    have hy := hX0 z hz
    have hΨd : DifferentiableAt ℝ Ψ (X (0, z)) :=
      (hX.primitive.smooth.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hd : HasFDerivAt (diskPrimitive X Ψ)
        ((fderiv ℝ Ψ (X (0, z))).comp ((L z).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))) z := by
      have h1 : HasFDerivAt (fun z : ℝ × ℝ => ((0 : ℝ), z))
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) z := hasFDerivAt_prodMk_right 0 z
      have h2 := (product_differentiableAt hXp (u := (0, z)) hz).hasFDerivAt.comp z h1
      exact hΨd.hasFDerivAt.comp z h2
    show quotientDensity B K X (0, z) * ((w z).2.1 * u.2 - (w z).2.2 * u.1) =
      -(fderiv ℝ (diskPrimitive X Ψ) z u)
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [fderiv_eq_inner_gradient, hX.primitive.gradient_eq _ hy,
      field_eq_smul_boozer hF hy, ← hLw z hz, apply_triple (L z) (w z), apply_triple (L z) (0, u),
      ← product_fderiv_time hXp hΦ hz 0, density_eq hF hX hXp hz 0]
    exact hamiltonian_identity _ _ _ _ _ _ _ _ _

end Projection

end QS.SingularDefect
