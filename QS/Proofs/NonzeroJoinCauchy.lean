module

public import QS.Defs.ActionAverage
public import QS.Defs.RotationMatch
public import QS.Proofs.NonzeroJoinGeometry
import QS.Proofs.NonzeroJoinCarleman
import QS.Proofs.NonzeroJoinNormal
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.NonzeroJoinVariation
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The local Cauchy assertion for `NonzeroPairingJoin` (`statements/NonzeroPairingJoin.md`), and
its input for `v = K - R`.

`local_cauchy` is stated for a general solenoidal `v` whose strain against `B` is a transported
multiple of `ds` on a band with angular leaves and action, with the
transported defect of `AngularDefect` (`𝓛_K B♭ = -h_s ds`). The proof has two steps.

* `normalized_system` (module `NonzeroJoinNormal`): for `U = v - (⟪B, v⟫ / A) K` the system
  `div U = ℓ₁(BU) + ℓ₀(U)`, `B²U = -∇⟪U, ∇𝓗⟫ + M₁(BU) + M₀(U)` with smooth coefficients, on
  any open set where `A ≠ 0`;
* `carleman_unique_continuation` (module `NonzeroJoinCarleman`): pure unique continuation for
  that system across a level of `s`.

The geometric guard is `⟪B × ∇F, ∇s⟫ ≠ 0`. It is the guard `d𝓗(∇s × B) ≠ 0` of the Carleman
step because `dp` vanishes on the tangent planes of the leaves (`pressure_deriv_tangent`, through
the leaf's chart).

`strain_sub_rotation` gives the strain hypothesis for `K - R` with `h = h_s`, from
`AngularDefect`, `[K, B] = 0` and skew symmetry of the derivative of `R`. -/

public section

namespace QS

namespace NonzeroJoin

open Filter Topology Set
open scoped ContDiff

/-- The pressure is constant on each leaf, so its differential vanishes on tangent vectors
(through the leaf's joint chart). -/
theorem pressure_deriv_tangent {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) (angles : HasAngularLeaves V B s I) {x : E3}
    (hx : x ∈ V) {z : E3} (hz : inner ℝ z (gradient s x) = 0) : fderiv ℝ p x z = 0 := by
  have ht : s x ∈ I := band.label.image_eq ▸ mem_image_of_mem s hx
  obtain ⟨X, M, N, b, hX, -⟩ := angles (s x) ht
  obtain ⟨u, rfl⟩ : x ∈ Set.range X := hX.range_eq ▸ ⟨hx, rfl⟩
  obtain ⟨w, hw⟩ := chart_tangent_surj band hX u hz
  have hXd : Differentiable ℝ X := hX.contDiff.differentiable (by simp)
  have hpd : DifferentiableAt ℝ p (X u) :=
    (band.equilibrium.pressure_smooth.differentiableOn (by simp)).differentiableAt
      (band.label.isOpen.mem_nhds hx)
  have hpX : p ∘ X = fun _ => p (X u) :=
    funext fun u' => band.label.pressure _ ht _ (chart_mem hX u') _ ⟨hx, rfl⟩
  have hc := fderiv_comp u hpd (hXd u)
  have h0 : fderiv ℝ (fun _ : ℝ × ℝ => p (X u)) u = 0 := by simp
  rw [hpX, h0] at hc
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) hc
  rw [← hw]
  simpa using this.symm

/-- **Local Cauchy assertion**. On a regular band with angular leaves and a regular angular
action, let `v` be a smooth solenoidal field whose strain against `B` is a transported
multiple of `ds`:
`⟪Dv(B), w⟫ + ⟪B, Dv(w)⟫ = -h ds(w)` with `B h = 0`. At a point with `A ≠ 0` and
`⟪B × ∇F, ∇s⟫ ≠ 0`, if `v` vanishes on one side `s < s(x₀)` or `s > s(x₀)` near the point,
then near the point `v` is the multiple `(⟪B, v⟫ / A) K` of the generator.
Proved from `normalized_system` and `carleman_unique_continuation`. -/
theorem local_cauchy {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) (angles : HasAngularLeaves V B s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (act : IsRegularAngularAction V B s I Φ K Ψ A a)
    (defect : HasRegularDefect V B p s Φ K Ψ a)
    {v : E3 → E3} {h : E3 → ℝ} (hv : ContDiffOn ℝ ∞ v V)
    (hdiv : ∀ x ∈ V, divergence v x = 0)
    (hh : ContDiffOn ℝ ∞ h V) (htransport : ∀ x ∈ V, fderiv ℝ h x (B x) = 0)
    (hstrain : ∀ x ∈ V, ∀ w : E3,
      inner ℝ (fderiv ℝ v x (B x)) w + inner ℝ (B x) (fderiv ℝ v x w) =
        -h x * fderiv ℝ s x w)
    {x₀ : E3} (hx₀ : x₀ ∈ V) (hA : A (s x₀) ≠ 0)
    (hQ : inner ℝ (cross (B x₀) (gradient (strengthSq B) x₀)) (gradient s x₀) ≠ 0)
    (hside : (∀ᶠ x in 𝓝 x₀, s x < s x₀ → v x = 0) ∨ (∀ᶠ x in 𝓝 x₀, s x₀ < s x → v x = 0)) :
    ∀ᶠ x in 𝓝 x₀, A (s x) • v x = inner ℝ (B x) (v x) • K x := by
  have hV := band.label.isOpen
  have hsI : ∀ x ∈ V, s x ∈ I := fun x hx => band.label.image_eq ▸ mem_image_of_mem s hx
  have hAs : ContDiffOn ℝ ∞ (fun x => A (s x)) V :=
    act.pairing_smooth.comp band.label.smooth hsI
  set W : Set E3 := V ∩ (fun x => A (s x)) ⁻¹' {0}ᶜ with hWdef
  have hW : IsOpen W := hAs.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
  have hWV : W ⊆ V := inter_subset_left
  have hWA : ∀ x ∈ W, A (s x) ≠ 0 := fun x hx => hx.2
  have hx₀W : x₀ ∈ W := ⟨hx₀, hA⟩
  obtain ⟨ℓ₀, ℓ₁, M₀, M₁, hℓ₀, hℓ₁, hM₀, hM₁, hdivU, hsecond⟩ :=
    normalized_system band act defect hv hdiv hh htransport hstrain hW hWV hWA
  have hBs := band.equilibrium.field_smooth
  have hU : ContDiffOn ℝ ∞ (acrossPart B K v s A) W := by
    have h1 : ContDiffOn ℝ ∞ (fun x => inner ℝ (B x) (v x) / A (s x)) W :=
      ((hBs.inner ℝ hv).mono hWV).div (hAs.mono hWV) hWA
    exact (hv.mono hWV).sub (h1.smul (act.action.generator_smooth.mono hWV))
  have hperp : ∀ x ∈ W, inner ℝ (acrossPart B K v s A x) (B x) = 0 := by
    intro x hx
    have hpair : inner ℝ (B x) (K x) = A (s x) := act.pairing x (hWV hx)
    simp only [acrossPart, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm (B x) (v x), real_inner_comm (B x) (K x), hpair]
    field_simp [hWA x hx]
    ring
  have hH : ContDiffOn ℝ ∞ (totalPressure B p) W := by
    have := (band.equilibrium.pressure_smooth.add ((hBs.norm_sq ℝ).div_const (2 : ℝ))).mono hWV
    exact this
  have hT : fderiv ℝ (totalPressure B p) x₀ (cross (gradient s x₀) (B x₀)) ≠ 0 := by
    have hpd : DifferentiableAt ℝ p x₀ :=
      (band.equilibrium.pressure_smooth.differentiableOn (by simp)).differentiableAt
        (hV.mem_nhds hx₀)
    have hFd : DifferentiableAt ℝ (strengthSq B) x₀ :=
      ((hBs.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx₀)).norm_sq ℝ
    have hderiv : HasFDerivAt (totalPressure B p)
        (fderiv ℝ p x₀ + (1 / 2 : ℝ) • fderiv ℝ (strengthSq B) x₀) x₀ := by
      have := hpd.hasFDerivAt.add (hFd.hasFDerivAt.const_smul (1 / 2 : ℝ))
      convert this using 1
      funext y
      simp only [totalPressure, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hderiv.fderiv, add_apply, smul_apply,
      pressure_deriv_tangent band angles hx₀ (inner_cross_self_left _ _), zero_add,
      fderiv_eq_inner_gradient, ← inner_cross_cycle, smul_eq_mul]
    exact mul_ne_zero (by norm_num) hQ
  have hBr : ∀ x ∈ W, fderiv ℝ s x (B x) = 0 := fun x hx => by
    rw [fderiv_eq_inner_gradient, real_inner_comm]
    exact band.label.tangent x (hWV hx)
  have hside' : (∀ᶠ x in 𝓝 x₀, s x < s x₀ → acrossPart B K v s A x = 0) ∨
      (∀ᶠ x in 𝓝 x₀, s x₀ < s x → acrossPart B K v s A x = 0) := by
    rcases hside with h | h
    · exact Or.inl (h.mono fun x hx hlt => by simp [acrossPart, hx hlt])
    · exact Or.inr (h.mono fun x hx hlt => by simp [acrossPart, hx hlt])
  have hzero := carleman_unique_continuation hW (hBs.mono hWV)
    (fun x hx => band.equilibrium.nonzero x (hWV hx))
    (fun x hx => band.equilibrium.solenoidal x (hWV hx)) hH (band.label.smooth.mono hWV) hBr
    hU hℓ₀ hℓ₁ hM₀ hM₁ hperp hdivU hsecond hx₀W hT hside'
  filter_upwards [hzero, hW.mem_nhds hx₀W] with x hUx hxW
  have hvx : v x = (inner ℝ (B x) (v x) / A (s x)) • K x := sub_eq_zero.mp hUx
  rw [hvx, smul_smul, mul_div_cancel₀ _ (hWA x hxW)]
  congr 1
  rw [← hvx]

/-- The cross product with a fixed vector is skew. -/
theorem inner_cross_skew (e b w : E3) :
    inner ℝ (cross e b) w + inner ℝ b (cross e w) = 0 := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The strain of `K - R` against `B` is `-h_s ds`: by `[K, B] = 0` it is `𝓛_K B♭`, which is
`-h_s ds` by `AngularDefect`, and `R` is a Killing field. -/
theorem strain_sub_rotation {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (act : IsRegularAngularAction V B s I Φ K Ψ A a)
    (defect : HasRegularDefect V B p s Φ K Ψ a) (o e : E3) :
    ∀ x ∈ V, ∀ w : E3,
      inner ℝ (fderiv ℝ (fun y => K y - rotationField o e y) x (B x)) w +
        inner ℝ (B x) (fderiv ℝ (fun y => K y - rotationField o e y) x w) =
      -labelDefect B s Φ a x * fderiv ℝ s x w := by
  intro x hx w
  have hV := band.label.isOpen
  have hKd : DifferentiableAt ℝ K x :=
    (act.action.generator_smooth.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx)
  have hd : fderiv ℝ (fun y => K y - rotationField o e y) x = fderiv ℝ K x - crossLeftCLM e := by
    rw [fderiv_fun_sub hKd (hasFDerivAt_rotationField o e x).differentiableAt,
      (hasFDerivAt_rotationField o e x).fderiv]
  have hcomm : fderiv ℝ K x (B x) = fderiv ℝ B x (K x) := by
    have := act.commute x hx
    rw [VectorField.lieBracket_eq] at this
    exact (sub_eq_zero.mp this).symm
  have hlie := defect.label_lie_eq x hx w
  simp only [lieMagneticForm] at hlie
  have hskew := inner_cross_skew e (B x) w
  rw [hd, sub_apply, sub_apply, crossLeftCLM_apply,
    crossLeftCLM_apply, inner_sub_left, inner_sub_right, hcomm]
  linarith

/-- `K - R` is smooth on the band. -/
theorem contDiffOn_sub_rotation {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3}
    (act : IsFreeCircleAction V Φ K) (o e : E3) :
    ContDiffOn ℝ ∞ (fun y => K y - rotationField o e y) V :=
  act.generator_smooth.sub (contDiff_rotationField o e).contDiffOn

/-- `K - R` is solenoidal on the band. -/
theorem divergence_sub_rotation {V : Set E3} (hV : IsOpen V) {Φ : ℝ → E3 → E3}
    {K : E3 → E3} (act : IsFreeCircleAction V Φ K) (hdivK : ∀ x ∈ V, divergence K x = 0)
    (o e : E3) : ∀ x ∈ V, divergence (fun y => K y - rotationField o e y) x = 0 := by
  intro x hx
  have hKd : DifferentiableAt ℝ K x :=
    (act.generator_smooth.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx)
  rw [divergence_sub hKd (hasFDerivAt_rotationField o e x).differentiableAt, hdivK x hx,
    divergence_rotationField, sub_zero]

end NonzeroJoin

end QS
