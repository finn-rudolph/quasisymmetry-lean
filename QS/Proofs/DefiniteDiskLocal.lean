module

public import QS.Proofs.DefiniteDiskRaw
import QS.Proofs.DefiniteDiskScale
import QS.Proofs.DefiniteDiskLevels
import QS.Proofs.DefiniteDiskTopology
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthAxis
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The local disk: the clauses of a raw disk that the construction must supply.

`IsLocalDisk` drops from `IsRawDisk ∧ RawCore` everything that follows from the rest and the core
data of `CoreActionExtension` and the signed label of `PrimitiveRanks`:

* the axis is smooth and closed (`smooth_axis_of`, `closed_axis_of`), from the position map;
* `S = (G + ωI)/b²` (`jacobian_of`): `|B|² = B·W/S` and `B·W = G + ω(u² + v²)J = G + ωI`;
* `g X_l = K(X)` (`generator_of`): differentiate `X(l + gt, z) = Φ_t X(l, z)` at `t = 0`;
* `d(Ψ∘X) = w(ψ)(u du + v dv)` (`primitive_of`): `∇Ψ = B × K = (g/S) W × X_l`;
* the axis is all of `Γ` once one axis point is (`core_of`), by the orbit clause of
  `CoreActionExtension`;
* the axis has positive curvature (`curvature_of`): it is a field line in arclength;
* `b = |B∘X|` is positive and smooth (`strength_pos_of`, `smooth_strength_of`);
* `β` is periodic in `l` (`periodic_of`): `(u² + v²)β = u B·X_u + v B·X_v` off the axis;
* `ε w > 0` on `[0, δ)` (`sign_of`): `w` has no zero, so one sign; the other sign would make
  `ε(Ψ - Ψ₀)` negative on small levels, against the signed label of `PrimitiveRanks`.

`IsLocalChart` drops in addition the arclength, the strength row and the angular factor, which
a rescaling of `l`, `b = |B∘X|` and `I = 2hJ` supply (`DefiniteDiskChart`). `IsOrientedChart`
also drops `w ≠ 0`, which holds near the axis by the definite Hessian
(`DefiniteDiskTransverse`), and `IsBoozerChart` drops `g > 0` (a rescaling of `l`) and
`S > 0`, which follows from `B ≠ 0` and the axis (`DefiniteDiskOrient`). The normalization
`db(0) = κ du` is a rotation (`DefiniteDiskRotate`). The local construction
`exists_local_disk` and `exists_raw_core` are in `DefiniteDiskConstruction`. -/

@[expose] public section

namespace QS.DefiniteDisk

open BoozerDisk
open scoped ContDiff Topology

/-- What the local construction must provide, in the original units, with any
longitudinal scale and orientation, without `g > 0`, `S > 0` (see `DefiniteDiskOrient`), `b`, `I`
(see `DefiniteDiskChart`) and `w ≠ 0` (see `DefiniteDiskTransverse`). -/
structure IsBoozerChart (U Γ : Set E3) (B : E3 → E3) (p : E3 → ℝ) (Φ : ℝ → E3 → E3)
    (d : BoozerDisk) : Prop where
  flux_pos : 0 < d.δ
  smooth : ContDiffOn ℝ ∞ d.X d.domain
  image : d.X '' d.domain ⊆ U
  fibers : ∀ y ∈ d.domain, ∀ y' ∈ d.domain,
    d.X y = d.X y' ↔ y.2 = y'.2 ∧ ∃ a : ℤ, y.1 - y'.1 = (a : ℝ) * d.period
  base : d.X (0, 0) ∈ Γ
  action : ∀ z ∈ d.disk, ∀ l t : ℝ, d.X (l + d.g * t, z) = Φ t (d.X (l, z))
  smooth_radial : ContDiffOn ℝ ∞ d.β d.domain
  smooth_G : ContDiffOn ℝ ∞ d.G d.fluxes
  smooth_J : ContDiffOn ℝ ∞ d.J d.fluxes
  smooth_speed : ContDiffOn ℝ ∞ d.omega d.fluxes
  smooth_pressure : ContDiffOn ℝ ∞ d.pPhys d.fluxes
  pressure : ∀ y ∈ d.domain, p (d.X y) = d.pPhys (ψ y.2)
  contravariant : ∀ y ∈ d.domain, B (d.X y) = (d.S y)⁻¹ • d.W y
  longitudinal : ∀ y ∈ d.domain, inner ℝ (B (d.X y)) (d.Xl y) = d.G (ψ y.2)
  covariant_u : ∀ y ∈ d.domain,
    inner ℝ (B (d.X y)) (d.Xu y) = y.2.1 * d.β y - y.2.2 * d.J (ψ y.2)
  covariant_v : ∀ y ∈ d.domain,
    inner ℝ (B (d.X y)) (d.Xv y) = y.2.2 * d.β y + y.2.1 * d.J (ψ y.2)

/-- A Boozer chart with positive speed and Jacobian. -/
structure IsOrientedChart (U Γ : Set E3) (B : E3 → E3) (p : E3 → ℝ) (Φ : ℝ → E3 → E3)
    (d : BoozerDisk) : Prop extends IsBoozerChart U Γ B p Φ d where
  g_pos : 0 < d.g
  positive : ∀ y ∈ d.domain, 0 < d.S y

/-- An oriented chart whose speed `w = gω` has no zero. -/
structure IsLocalChart (U Γ : Set E3) (B : E3 → E3) (p : E3 → ℝ) (Φ : ℝ → E3 → E3)
    (d : BoozerDisk) : Prop extends IsOrientedChart U Γ B p Φ d where
  transverse : ∀ h ∈ d.fluxes, d.w h ≠ 0

/-- A local chart in arclength, with `b = |B∘X|` and `I = 2hJ`. -/
structure IsLocalDisk (U Γ : Set E3) (B : E3 → E3) (p : E3 → ℝ) (Φ : ℝ → E3 → E3)
    (d : BoozerDisk) : Prop extends IsLocalChart U Γ B p Φ d where
  unit_speed : ∀ l : ℝ, ‖deriv d.axis l‖ = 1
  smooth_I : ContDiffOn ℝ ∞ d.I d.fluxes
  angular_factor : ∀ h ∈ d.fluxes, d.I h = 2 * h * d.J h
  strength : ∀ y ∈ d.domain, ‖B (d.X y)‖ = d.b y.2

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ ε κ : ℝ} {d : BoozerDisk}

/-! ### The axis -/

theorem smooth_axis_of (hX : ContDiffOn ℝ ∞ d.X d.domain) (hδ : 0 < d.δ) :
    ContDiff ℝ ∞ d.axis := by
  have hc : ContDiff ℝ ∞ (fun l : ℝ => ((l, 0) : ℝ × ℝ × ℝ)) := contDiff_id.prodMk contDiff_const
  exact hX.comp_contDiff hc (fun l => axis_mem_domain hδ l)

theorem closed_axis_of (hX : ContDiffOn ℝ ∞ d.X d.domain) (hδ : 0 < d.δ) (hg : 0 < d.g)
    (hfib : ∀ y ∈ d.domain, ∀ y' ∈ d.domain,
      d.X y = d.X y' ↔ y.2 = y'.2 ∧ ∃ a : ℤ, y.1 - y'.1 = (a : ℝ) * d.period)
    (hunit : ∀ l : ℝ, ‖deriv d.axis l‖ = 1) : IsClosedCurve d.axis d.period where
  period_pos := by unfold period; positivity
  periodic l := by
    show d.X (l + d.period, 0) = d.X (l, 0)
    rw [hfib _ (axis_mem_domain hδ _) _ (axis_mem_domain hδ _)]
    exact ⟨rfl, 1, by push_cast; ring⟩
  contDiff := (smooth_axis_of hX hδ).of_le (by simp)
  injOn l hl l' hl' heq := by
    obtain ⟨-, k, hk⟩ := (hfib _ (axis_mem_domain hδ l) _ (axis_mem_domain hδ l')).1 heq
    have hP : 0 < d.period := by unfold period; positivity
    have h1 : -d.period < (k : ℝ) * d.period := by rw [← hk]; linarith [hl.1, hl'.2]
    have h2 : (k : ℝ) * d.period < d.period := by rw [← hk]; linarith [hl.2, hl'.1]
    have hk1 : (k : ℝ) < 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hk2 : (-1 : ℝ) < k := by
      by_contra hc
      push Not at hc
      nlinarith
    have hk0 : k = 0 := by
      have e1 : k < 1 := by exact_mod_cast hk1
      have e2 : -1 < k := by exact_mod_cast hk2
      omega
    rw [hk0] at hk
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  deriv_ne_zero l := by
    intro h0
    have := hunit l
    rw [h0, norm_zero] at this
    exact zero_ne_one this

theorem core_of (hδ : 0 < d.δ) (hg : 0 < d.g) (hbase : d.X (0, 0) ∈ Γ)
    (haction : ∀ z ∈ d.disk, ∀ l t : ℝ, d.X (l + d.g * t, z) = Φ t (d.X (l, z)))
    (horbit : ∀ x ∈ Γ, Set.range (fun v => Φ v x) = Γ) : Set.range d.axis = Γ := by
  rw [← horbit _ hbase]
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨l / d.g, ?_⟩
    show Φ (l / d.g) (d.X (0, 0)) = d.X (l, 0)
    rw [← haction 0 (zero_mem_disk hδ) 0 (l / d.g)]
    congr 1
    rw [mul_div_cancel₀ l hg.ne', zero_add]
  · rintro ⟨t, rfl⟩
    refine ⟨d.g * t, ?_⟩
    show d.X (d.g * t, 0) = Φ t (d.X (0, 0))
    rw [← haction 0 (zero_mem_disk hδ) 0 t, zero_add]

/-- On the axis `X_l = B/|B|`, so the axis is a field line in arclength and its Frenet curvature
is the length of the field-line curvature vector, positive by `CoreActionExtension`. -/
theorem curvature_of (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hX : ContDiffOn ℝ ∞ d.X d.domain) (hδ : 0 < d.δ) (himg : d.X '' d.domain ⊆ U)
    (hcore : Set.range d.axis = Γ)
    (hcon : ∀ y ∈ d.domain, B (d.X y) = (d.S y)⁻¹ • d.W y) (hpos : ∀ y ∈ d.domain, 0 < d.S y)
    (hunit : ∀ l : ℝ, ‖deriv d.axis l‖ = 1) (l : ℝ) : 0 < Frenet.curvature d.axis l := by
  have hE := hF.equilibrium
  have hderiv : ∀ l : ℝ, deriv d.axis l = d.Xl (l, 0) := fun l =>
    (hasDerivAt_axis hX hδ l).deriv
  have hT : ∀ l : ℝ, deriv d.axis l = fieldTangent B (d.axis l) := by
    intro l
    have hm := axis_mem_domain hδ l
    have hB : B (d.axis l) = (d.S (l, 0))⁻¹ • d.Xl (l, 0) := by
      show B (d.X (l, 0)) = _
      rw [hcon _ hm]
      congr 1
      simp [W]
    have hn : ‖d.Xl (l, 0)‖ = 1 := by rw [← hderiv]; exact hunit l
    have hSi : 0 < (d.S (l, 0))⁻¹ := inv_pos.2 (hpos _ hm)
    rw [fieldTangent, hB, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hSi, smul_smul,
      inv_mul_cancel₀ hSi.ne', one_smul, hderiv]
  have hxU : d.axis l ∈ U := himg ⟨(l, 0), axis_mem_domain hδ l, rfl⟩
  have hxΓ : d.axis l ∈ Γ := hcore ▸ ⟨l, rfl⟩
  have hBd : DifferentiableAt ℝ B (d.axis l) :=
    (hE.field_smooth.differentiableOn (by simp)).differentiableAt (hE.isOpen.mem_nhds hxU)
  have hTd := QS.Axial.differentiableAt_fieldTangent hBd (hE.nonzero _ hxU)
  have hfun : deriv d.axis = fun l => fieldTangent B (d.axis l) := funext hT
  have h2 : deriv (deriv d.axis) l = fieldCurvature B (d.axis l) := by
    rw [hfun]
    have := (hTd.hasFDerivAt.comp_hasDerivAt l (hasDerivAt_axis hX hδ l)).deriv
    rw [← hderiv l, hT l] at this
    exact this
  show 0 < ‖deriv (deriv d.axis) l‖
  rw [h2]
  exact hC.curvature_pos _ hxΓ

/-! ### The strength and the radial coefficient -/

/-- `b(z) = |B(X(0, z))|` is positive. -/
theorem strength_pos_of (hE : IsEquilibrium U B p) (himg : d.X '' d.domain ⊆ U)
    (hstr : ∀ y ∈ d.domain, ‖B (d.X y)‖ = d.b y.2) {z : ℝ × ℝ} (hz : z ∈ d.disk) :
    0 < d.b z := by
  have hy : ((0 : ℝ), z) ∈ d.domain := ⟨trivial, hz⟩
  rw [← hstr _ hy]
  exact norm_pos_iff.2 (hE.nonzero _ (himg ⟨_, hy, rfl⟩))

/-- `b(z) = |B(X(0, z))|` is smooth: `B` is smooth and has no zero. -/
theorem smooth_strength_of (hE : IsEquilibrium U B p) (hX : ContDiffOn ℝ ∞ d.X d.domain)
    (himg : d.X '' d.domain ⊆ U) (hstr : ∀ y ∈ d.domain, ‖B (d.X y)‖ = d.b y.2) :
    ContDiffOn ℝ ∞ d.b d.disk := by
  have hs : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ((0 : ℝ), z)) d.disk :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hmaps : Set.MapsTo (fun z : ℝ × ℝ => ((0 : ℝ), z)) d.disk d.domain :=
    fun z hz => ⟨trivial, hz⟩
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => d.X (0, z)) d.disk := hX.comp hs hmaps
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => B (d.X (0, z))) d.disk :=
    hE.field_smooth.comp h1 (fun z hz => himg ⟨_, hmaps hz, rfl⟩)
  have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ‖B (d.X (0, z))‖) d.disk :=
    h2.norm ℝ (fun z hz => hE.nonzero _ (himg ⟨_, hmaps hz, rfl⟩))
  exact h3.congr (fun z hz => (hstr _ (hmaps hz)).symm)

/-- `β` is periodic in `l`: off the axis `(u² + v²) β = u B·X_u + v B·X_v`, and `X` is periodic;
on the axis by continuity. -/
theorem periodic_of (hδ : 0 < d.δ) (hβ : ContDiffOn ℝ ∞ d.β d.domain)
    (hfib : ∀ y ∈ d.domain, ∀ y' ∈ d.domain,
      d.X y = d.X y' ↔ y.2 = y'.2 ∧ ∃ a : ℤ, y.1 - y'.1 = (a : ℝ) * d.period)
    (hcu : ∀ y ∈ d.domain,
      inner ℝ (B (d.X y)) (d.Xu y) = y.2.1 * d.β y - y.2.2 * d.J (ψ y.2))
    (hcv : ∀ y ∈ d.domain,
      inner ℝ (B (d.X y)) (d.Xv y) = y.2.2 * d.β y + y.2.1 * d.J (ψ y.2)) :
    ∀ z ∈ d.disk, Function.Periodic (fun l => d.β (l, z)) d.period := by
  set c : ℝ × ℝ × ℝ := (d.period, 0) with hc
  have hmem : ∀ y ∈ d.domain, y + c ∈ d.domain := fun y hy =>
    ⟨trivial, by simpa [hc] using hy.2⟩
  have hper : ∀ y ∈ d.domain, d.X (y + c) = d.X y := fun y hy =>
    (hfib _ (hmem y hy) _ hy).2 ⟨by simp [hc], 1, by simp [hc]⟩
  have hder : ∀ y ∈ d.domain, fderiv ℝ d.X (y + c) = fderiv ℝ d.X y := by
    intro y hy
    rw [← fderiv_comp_add_right]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(isOpen_domain d).mem_nhds hy] with w hw using hper w hw
  have hoff : ∀ l : ℝ, ∀ z ∈ d.disk, z ≠ 0 → d.β (l + d.period, z) = d.β (l, z) := by
    intro l z hz hz0
    have hy : ((l, z) : ℝ × ℝ × ℝ) ∈ d.domain := ⟨trivial, hz⟩
    have hyc : ((l, z) : ℝ × ℝ × ℝ) + c = (l + d.period, z) := by simp [hc]
    have hy' : ((l + d.period, z) : ℝ × ℝ × ℝ) ∈ d.domain := ⟨trivial, hz⟩
    have eX : d.X (l + d.period, z) = d.X (l, z) := by rw [← hyc]; exact hper _ hy
    have eu : d.Xu (l + d.period, z) = d.Xu (l, z) := by
      simp only [Xu]; rw [← hyc, hder _ hy]
    have ev : d.Xv (l + d.period, z) = d.Xv (l, z) := by
      simp only [Xv]; rw [← hyc, hder _ hy]
    have h1 := hcu _ hy
    have h2 := hcv _ hy
    have h3 := hcu _ hy'
    have h4 := hcv _ hy'
    rw [eX, eu] at h3
    rw [eX, ev] at h4
    simp only at h1 h2 h3 h4
    have hq : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := by
      intro h0
      apply hz0
      have e1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      have e2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      exact Prod.ext e1 e2
    have : (z.1 ^ 2 + z.2 ^ 2) * d.β (l + d.period, z) = (z.1 ^ 2 + z.2 ^ 2) * d.β (l, z) := by
      linear_combination z.1 * h1 - z.1 * h3 + z.2 * h2 - z.2 * h4
    exact mul_left_cancel₀ hq this
  intro z hz l
  show d.β (l + d.period, z) = d.β (l, z)
  by_cases hz0 : z = 0
  swap
  · exact hoff l z hz hz0
  subst hz0
  have hβc : ∀ l' : ℝ, ContinuousAt (fun z : ℝ × ℝ => d.β (l', z)) 0 := fun l' =>
    ContinuousAt.comp (g := d.β) (f := fun z : ℝ × ℝ => ((l', z) : ℝ × ℝ × ℝ))
      (hβ.continuousOn.continuousAt ((isOpen_domain d).mem_nhds (axis_mem_domain hδ l')))
      (continuous_const.prodMk continuous_id).continuousAt
  set F : ℝ × ℝ → ℝ := fun z => d.β (l + d.period, z) - d.β (l, z) with hF
  have hFc : ContinuousAt F 0 := (hβc (l + d.period)).sub (hβc l)
  have hev : F =ᶠ[𝓝[≠] (0 : ℝ × ℝ)] fun _ => 0 := by
    have hdisk : d.disk ∈ 𝓝[≠] (0 : ℝ × ℝ) :=
      nhdsWithin_le_nhds ((isOpen_disk d).mem_nhds (zero_mem_disk hδ))
    filter_upwards [hdisk, self_mem_nhdsWithin] with z hz hz0
    simp only [hF, hoff l z hz hz0, sub_self]
  have h1 : Filter.Tendsto F (𝓝[≠] (0 : ℝ × ℝ)) (𝓝 (F 0)) :=
    hFc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto F (𝓝[≠] (0 : ℝ × ℝ)) (𝓝 0) := tendsto_const_nhds.congr' hev.symm
  have h3 := tendsto_nhds_unique h1 h2
  simp only [hF] at h3
  linarith

/-! ### The Jacobian -/

theorem jacobian_of {y : ℝ × ℝ × ℝ} (hS : 0 < d.S y) (hb : 0 < d.b y.2)
    (hstr : ‖B (d.X y)‖ = d.b y.2) (hcon : B (d.X y) = (d.S y)⁻¹ • d.W y)
    (hlong : inner ℝ (B (d.X y)) (d.Xl y) = d.G (ψ y.2))
    (hcu : inner ℝ (B (d.X y)) (d.Xu y) = y.2.1 * d.β y - y.2.2 * d.J (ψ y.2))
    (hcv : inner ℝ (B (d.X y)) (d.Xv y) = y.2.2 * d.β y + y.2.1 * d.J (ψ y.2))
    (hI : d.I (ψ y.2) = 2 * ψ y.2 * d.J (ψ y.2)) :
    d.S y = (d.G (ψ y.2) + d.omega (ψ y.2) * d.I (ψ y.2)) / d.b y.2 ^ 2 := by
  have hBW : inner ℝ (B (d.X y)) (d.W y) =
      d.G (ψ y.2) + d.omega (ψ y.2) * d.I (ψ y.2) := by
    rw [W, inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, hlong, hcu, hcv, hI]
    simp only [ψ, q]
    ring
  have hBB : inner ℝ (B (d.X y)) (B (d.X y)) =
      inner ℝ (B (d.X y)) ((d.S y)⁻¹ • d.W y) := by
    rw [← hcon]
  rw [real_inner_self_eq_norm_sq, hstr, real_inner_smul_right, hBW] at hBB
  rw [eq_div_iff (pow_pos hb 2).ne', hBB]
  field_simp

/-! ### The generator and the primitive -/

theorem generator_of (hX : ContDiffOn ℝ ∞ d.X d.domain) (hact : IsFreeCircleAction U Φ K)
    (himg : d.X '' d.domain ⊆ U)
    (haction : ∀ z ∈ d.disk, ∀ l t : ℝ, d.X (l + d.g * t, z) = Φ t (d.X (l, z)))
    {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) : d.g • d.Xl y = K (d.X y) := by
  have hd : DifferentiableAt ℝ d.X y :=
    (hX.differentiableOn (by simp)).differentiableAt ((isOpen_domain d).mem_nhds hy)
  have hc : HasDerivAt (fun t : ℝ => ((y.1 + d.g * t, y.2) : ℝ × ℝ × ℝ))
      ((d.g, 0) : ℝ × ℝ × ℝ) 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul d.g).const_add y.1
    exact (h1.prodMk (hasDerivAt_const (0 : ℝ) y.2)).congr_deriv (by ext <;> simp)
  have hy0 : ((y.1 + d.g * 0, y.2) : ℝ × ℝ × ℝ) = y := by simp
  have hd' : HasFDerivAt d.X (fderiv ℝ d.X y) ((y.1 + d.g * 0, y.2) : ℝ × ℝ × ℝ) := by
    rw [hy0]; exact hd.hasFDerivAt
  have h1 := hd'.comp_hasDerivAt (0 : ℝ) hc
  have hfun : (d.X ∘ fun t : ℝ => ((y.1 + d.g * t, y.2) : ℝ × ℝ × ℝ)) =
      fun t => Φ t (d.X y) := by
    funext t
    exact haction y.2 hy.2 y.1 t
  rw [hfun] at h1
  have hU : d.X y ∈ U := himg ⟨y, hy, rfl⟩
  have h2 := hact.velocity (d.X y) hU 0
  rw [hact.zero _ hU] at h2
  have h3 := h1.unique h2
  rw [← h3]
  have : ((d.g, 0) : ℝ × ℝ × ℝ) = d.g • ((1, 0, 0) : ℝ × ℝ × ℝ) := by ext <;> simp
  rw [this, map_smul]
  rfl

/-- The triple-product identity behind `primitive_of`. -/
theorem inner_cross_W (a b c : E3) (hS : inner ℝ a (cross b c) ≠ 0) (om u v α v₁ v₂ v₃ : ℝ) :
    inner ℝ (cross ((inner ℝ a (cross b c))⁻¹ • (c + om • (u • b - v • a))) (α • c))
      (v₁ • c + v₂ • a + v₃ • b) = α * om * (u * v₂ + v * v₃) := by
  set S := inner ℝ a (cross b c) with hSdef
  have e1 : inner ℝ (cross b c) c = 0 := inner_cross_self_right b c
  have e2 : inner ℝ (cross b c) a = S := by rw [real_inner_comm]
  have e3 : inner ℝ (cross b c) b = 0 := inner_cross_self_left b c
  have e4 : inner ℝ (cross a c) c = 0 := inner_cross_self_right a c
  have e5 : inner ℝ (cross a c) a = 0 := inner_cross_self_left a c
  have e6 : inner ℝ (cross a c) b = -S := by
    rw [inner_cross_eq, cross_swap c b, inner_neg_right]
  have hcc : cross c c = 0 := cross_self_eq_zero c
  rw [cross_smul_left, cross_smul_right, cross_add_left, cross_smul_left, cross_sub_left,
    cross_smul_left, cross_smul_left, hcc, zero_add]
  simp only [inner_smul_left, inner_add_right, inner_sub_left,
    real_inner_smul_right, e1, e2, e3, e4, e5, e6, RCLike.conj_to_real]
  field_simp
  ring

theorem primitive_of (hΨ : IsActionPrimitive U B K Ψ) (hU : IsOpen U)
    (hX : ContDiffOn ℝ ∞ d.X d.domain) (himg : d.X '' d.domain ⊆ U)
    (hgen : ∀ y ∈ d.domain, d.g • d.Xl y = K (d.X y))
    (hcon : ∀ y ∈ d.domain, B (d.X y) = (d.S y)⁻¹ • d.W y) (hpos : ∀ y ∈ d.domain, 0 < d.S y)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (Ψ ∘ d.X) y v = d.w (ψ y.2) * (y.2.1 * v.2.1 + y.2.2 * v.2.2) := by
  have hXy : d.X y ∈ U := himg ⟨y, hy, rfl⟩
  have hΨd : DifferentiableAt ℝ Ψ (d.X y) :=
    (hΨ.smooth.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hXy)
  have hd : DifferentiableAt ℝ d.X y :=
    (hX.differentiableOn (by simp)).differentiableAt ((isOpen_domain d).mem_nhds hy)
  rw [fderiv_comp y hΨd hd, ContinuousLinearMap.comp_apply, fderiv_eq_inner_gradient,
    hΨ.gradient_eq _ hXy, fderiv_X_apply, ← hgen y hy, hcon y hy, W, S]
  rw [inner_cross_W _ _ _ (hpos y hy).ne']
  simp only [w]

/-! ### The sign -/

theorem const_sign {c : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S) (hc : ContinuousOn c S)
    (h0 : ∀ x ∈ S, c x ≠ 0) : (∀ x ∈ S, 0 < c x) ∨ (∀ x ∈ S, c x < 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hx0⟩, ⟨y, hy, hy0⟩⟩ := hcon
  have hx' : c x < 0 := lt_of_le_of_ne hx0 (h0 x hx)
  have hy' : 0 < c y := lt_of_le_of_ne hy0 (h0 y hy).symm
  obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hx hy hc ⟨hx'.le, hy'.le⟩
  exact h0 z hz hz0

/-- `ε w > 0`: the speed has one sign, and the signed label of `PrimitiveRanks` fixes it. -/
theorem sign_of (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (hsig : HasPrimitiveSignature Γ K Ψ 2 ε)
    (h : IsRawDisk U B p κ d) (hcore : Set.range d.axis = Γ)
    (hprim : ∀ y ∈ d.domain, ∀ v : ℝ × ℝ × ℝ,
      fderiv ℝ (Ψ ∘ d.X) y v = d.w (ψ y.2) * (y.2.1 * v.2.1 + y.2.2 * v.2.2)) :
    ∀ h ∈ d.fluxes, 0 < ε * d.w h := by
  have hcont : ContinuousOn (fun h => ε * d.w h) d.fluxes :=
    continuousOn_const.mul (continuousOn_const.mul h.smooth_speed.continuousOn)
  have hne : ∀ h ∈ d.fluxes, ε * d.w h ≠ 0 := by
    intro hh hm
    have hε0 : ε ≠ 0 := by rcases hsig.sign with h' | h' <;> rw [h'] <;> norm_num
    exact mul_ne_zero hε0 (h.transverse hh hm)
  rcases const_sign (convex_Ico 0 d.δ).isPreconnected hcont hne with hpos | hneg
  · exact hpos
  exfalso
  -- the other sign: `-ε (Ψ - Ψ₀)` increases from the core
  have hf : IsFluxFunction d (Ψ ∘ d.X) :=
    ⟨fun y hy => ((hC.extended.primitive.smooth.differentiableOn (by simp)).differentiableAt
      (hF.equilibrium.isOpen.mem_nhds (h.image ⟨y, hy, rfl⟩))).comp y
      ((h.smooth.differentiableOn (by simp)).differentiableAt ((isOpen_domain d).mem_nhds hy)),
     hprim⟩
  have hmono := strictMonoOn_level (ε := -ε) hf (fun hh hm => by
    have := hneg hh hm
    linarith)
  obtain ⟨t₁, ht₁, g, AP, P, δ₁, -, -, -, hu, -⟩ :=
    QS.PrimitiveRank.signedLabel U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ hC 2 ε hsig (by norm_num)
  obtain ⟨η, hη, hηO⟩ := eventually_mem h hcore isOpen_interior (hF.enclosed t₁ ht₁).2
  set hh := min η d.δ / 2 with hhdef
  have hmin : 0 < min η d.δ := lt_min hη h.flux_pos
  have hhpos : 0 < hh := by positivity
  have hhη : hh < η := by have := min_le_left η d.δ; linarith
  have hhδ : hh < d.δ := by have := min_le_right η d.δ; linarith
  have hfx : hh ∈ d.fluxes := ⟨hhpos.le, hhδ⟩
  have h0 : (0 : ℝ) ∈ d.fluxes := ⟨le_rfl, h.flux_pos⟩
  have hm := hmono h0 hfx hhpos
  simp only at hm
  -- the value on the axis
  have hval0 : levelValue (Ψ ∘ d.X) 0 = Ψ₀ := by
    show Ψ (d.X (0, (Real.sqrt (2 * 0), 0))) = Ψ₀
    have hX0 : d.X (0, (Real.sqrt (2 * 0), 0)) ∈ Γ := by
      rw [← hcore]
      exact ⟨0, by simp [axis]; rfl⟩
    exact hC.value _ hX0
  -- the value on a small level from the signed label
  have hray : ((0 : ℝ), ((Real.sqrt (2 * hh), 0) : ℝ × ℝ)) ∈ d.domain :=
    ⟨trivial, sqrt_mem_disk hfx⟩
  have hψ : ψ (((0 : ℝ), ((Real.sqrt (2 * hh), 0) : ℝ × ℝ)) : ℝ × ℝ × ℝ).2 = hh :=
    psi_sqrt hhpos.le
  have hXU : d.X (0, (Real.sqrt (2 * hh), 0)) ∈ U := h.image ⟨_, hray, rfl⟩
  have hXΓ : d.X (0, (Real.sqrt (2 * hh), 0)) ∉ Γ := by
    rw [← hcore]
    rintro ⟨l, hl⟩
    have h1 := ((h.fibers _ hray (l, 0) (axis_mem_domain h.flux_pos l)).1 hl.symm).1
    have h2 : ψ (((0 : ℝ), ((Real.sqrt (2 * hh), 0) : ℝ × ℝ)) : ℝ × ℝ × ℝ).2 = 0 := by
      rw [h1]; simp [ψ, q]
    rw [hψ] at h2
    exact hhpos.ne' h2
  have hin := interior_subset (hηO _ hray (by rw [hψ]; exact hhη))
  have hupos := (hu _ ⟨hin, hXΓ⟩).1
  simp only at hupos
  have : ε * (levelValue (Ψ ∘ d.X) hh - Ψ₀) > 0 := hupos
  rw [← hval0] at this
  linarith

/-! ### From the local disk to the raw disk -/

theorem isRawDisk_of_local (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (h : IsLocalDisk U Γ B p Φ d)
    (hlin : ∀ z : ℝ × ℝ, fderiv ℝ d.b 0 z = κ * z.1) : IsRawDisk U B p κ d where
  flux_pos := h.flux_pos
  g_pos := h.g_pos
  smooth := h.smooth
  image := h.image
  fibers := h.fibers
  positive := h.positive
  closed_axis := closed_axis_of h.smooth h.flux_pos h.g_pos h.fibers h.unit_speed
  smooth_axis := smooth_axis_of h.smooth h.flux_pos
  unit_speed := h.unit_speed
  curvature_pos := curvature_of hF hC h.smooth h.flux_pos h.image
    (core_of h.flux_pos h.g_pos h.base h.action hC.orbit) h.contravariant h.positive h.unit_speed
  smooth_strength := smooth_strength_of hF.equilibrium h.smooth h.image h.strength
  strength_pos _ hz := strength_pos_of hF.equilibrium h.image h.strength hz
  linear_strength := hlin
  smooth_radial := h.smooth_radial
  periodic := periodic_of h.flux_pos h.smooth_radial h.fibers h.covariant_u h.covariant_v
  smooth_G := h.smooth_G
  smooth_I := h.smooth_I
  smooth_J := h.smooth_J
  smooth_speed := h.smooth_speed
  smooth_pressure := h.smooth_pressure
  angular_factor := h.angular_factor
  transverse := h.transverse
  strength := h.strength
  pressure := h.pressure
  contravariant := h.contravariant
  jacobian y hy := jacobian_of (h.positive y hy)
    (strength_pos_of hF.equilibrium h.image h.strength hy.2) (h.strength y hy)
    (h.contravariant y hy) (h.longitudinal y hy) (h.covariant_u y hy) (h.covariant_v y hy)
    (h.angular_factor _ ⟨by simp only [ψ, q]; positivity, hy.2⟩)
  longitudinal := h.longitudinal
  covariant_u := h.covariant_u
  covariant_v := h.covariant_v

theorem rawCore_of_local (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (hsig : HasPrimitiveSignature Γ K Ψ 2 ε)
    (h : IsLocalDisk U Γ B p Φ d) (hlin : ∀ z : ℝ × ℝ, fderiv ℝ d.b 0 z = κ * z.1) :
    RawCore Γ Φ K Ψ ε d := by
  have hcore := core_of h.flux_pos h.g_pos h.base h.action hC.orbit
  have hgen : ∀ y ∈ d.domain, d.g • d.Xl y = K (d.X y) := fun y hy =>
    generator_of h.smooth hC.extended.action h.image h.action hy
  have hprim : ∀ y ∈ d.domain, ∀ v : ℝ × ℝ × ℝ,
      fderiv ℝ (Ψ ∘ d.X) y v = d.w (ψ y.2) * (y.2.1 * v.2.1 + y.2.2 * v.2.2) := fun y hy v =>
    primitive_of hC.extended.primitive hF.equilibrium.isOpen h.smooth h.image hgen
      h.contravariant h.positive hy v
  exact ⟨hcore, h.action, hgen, hprim,
    sign_of hF hC hsig (isRawDisk_of_local hF hC h hlin) hcore hprim⟩

end QS.DefiniteDisk
