module

public import QS.Defs.NormalJets
public import QS.Defs.CoreAction
import QS.Lib.Vector3
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.PrimitiveRankHessian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! The rank and signature clause of `PrimitiveRanks`.

* `pos_on_ray`: a positive second derivative at a critical point gives positive increments on a
  short ray.
* `no_opposite_signs`: rays from two core points meet one small leaf, where `Ψ` is constant,
  so the second derivative never takes both signs on the core.
* `exists_signature`: with `rank_transport` (one rank on the orbit `Γ`) and
  `eq_zero_of_semidefinite` (a semidefinite form vanishing at `v` kills `v`), rank two is
  definite on the normal plane. -/

public section

namespace QS

namespace PrimitiveRank

open scoped ContDiff
open Set Filter Topology

/-! ### Rays -/

/-- A positive second derivative at a critical point gives positive increments on a short ray. -/
theorem pos_on_ray {f : E3 → ℝ} {x a : E3} {σ : ℝ}
    (hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) x) (hcrit : fderiv ℝ f x = 0)
    (hpos : 0 < σ * fderiv ℝ (fderiv ℝ f) x a a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioo (0 : ℝ) ε, 0 < σ * (f (x + r • a) - f x) := by
  have hline : ∀ r : ℝ, HasDerivAt (fun r : ℝ => x + r • a) a r := fun r => by
    simpa using ((hasDerivAt_id r).smul_const a).const_add x
  -- the derivative along the ray has positive slope at zero
  have hh : HasDerivAt (fun r : ℝ => σ * fderiv ℝ f (x + r • a) a)
      (σ * fderiv ℝ (fderiv ℝ f) x a a) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ f (x + r • a)) (fderiv ℝ (fderiv ℝ f) x a) 0 :=
      hf2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)
    have h2 := (h1.clm_apply (hasDerivAt_const (0 : ℝ) a)).const_mul σ
    simpa using h2
  have hslope := hasDerivAt_iff_tendsto_slope.1 hh
  have hev : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      0 < slope (fun r : ℝ => σ * fderiv ℝ f (x + r • a) a) 0 r :=
    hslope.eventually (isOpen_Ioi.mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₁, hε₁, hε₁r⟩ := hev
  have hline_c : Tendsto (fun r : ℝ => x + r • a) (𝓝 0) (𝓝 x) := by
    have := (hline 0).continuousAt.tendsto
    simpa using this
  have hd := hline_c.eventually hfd
  rw [Metric.eventually_nhds_iff] at hd
  obtain ⟨ε₂, hε₂, hε₂r⟩ := hd
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun r hr => ?_⟩
  have hdiff : ∀ t ∈ Icc 0 r, DifferentiableAt ℝ f (x + t • a) := fun t ht => by
    apply hε₂r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (lt_of_lt_of_le hr.2 (min_le_right _ _))
  have hg : ∀ t ∈ Icc 0 r, HasDerivAt (fun t : ℝ => σ * (f (x + t • a) - f x))
      (σ * fderiv ℝ f (x + t • a) a) t := fun t ht => by
    have := (hdiff t ht).hasFDerivAt.comp_hasDerivAt t (hline t)
    exact (this.sub_const (f x)).const_mul σ
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => σ * (f (x + t • a) - f x)) (fun t => σ * fderiv ℝ f (x + t • a) a) hr.1
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  have hcpos : 0 < σ * fderiv ℝ f (x + c • a) a := by
    have hcd : dist c 0 < ε₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
      exact lt_of_lt_of_le hc.2 (lt_of_lt_of_le hr.2 (min_le_left _ _)).le
    have := hε₁r hcd hc.1.ne'
    rw [slope_def_field] at this
    have h' : 0 < σ * fderiv ℝ f (x + c • a) a / c := by simpa [hcrit] using this
    exact (div_pos_iff_of_pos_right hc.1).1 h'
  rw [hceq] at hcpos
  simp only [zero_smul, add_zero, sub_self, mul_zero, sub_zero] at hcpos
  exact (div_pos_iff_of_pos_right hr.1).1 hcpos

/-- A positive second derivative at a critical point gives positive directional derivatives on a
short ray. -/
theorem deriv_pos_on_ray {f : E3 → ℝ} {x a : E3} {σ : ℝ}
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) x) (hcrit : fderiv ℝ f x = 0)
    (hpos : 0 < σ * fderiv ℝ (fderiv ℝ f) x a a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioo (0 : ℝ) ε, 0 < σ * fderiv ℝ f (x + r • a) a := by
  have hline : HasDerivAt (fun r : ℝ => x + r • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
  have hh : HasDerivAt (fun r : ℝ => σ * fderiv ℝ f (x + r • a) a)
      (σ * fderiv ℝ (fderiv ℝ f) x a a) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ f (x + r • a)) (fderiv ℝ (fderiv ℝ f) x a) 0 :=
      hf2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have h2 := (h1.clm_apply (hasDerivAt_const (0 : ℝ) a)).const_mul σ
    simpa using h2
  have hev : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      0 < slope (fun r : ℝ => σ * fderiv ℝ f (x + r • a) a) 0 r :=
    (hasDerivAt_iff_tendsto_slope.1 hh).eventually (isOpen_Ioi.mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hεr⟩ := hev
  refine ⟨ε, hε, fun r hr => ?_⟩
  have hrd : dist r 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2
  have := hεr hrd hr.1.ne'
  rw [slope_def_field] at this
  have h' : 0 < σ * fderiv ℝ f (x + r • a) a / r := by simpa [hcrit] using this
  exact (div_pos_iff_of_pos_right hr.1).1 h'

/-! ### Signs and ranks on the core -/

section Core

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}

theorem primitive_ray (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x b : E3} (hx : x ∈ Γ) {σ : ℝ}
    (hpos : 0 < σ * fderiv ℝ (fderiv ℝ Ψ) x b b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioo (0 : ℝ) ε, 0 < σ * (Ψ (x + r • b) - Ψ₀) := by
  have hxU := core_subset hF hx
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Ψ y :=
    eventually_of_mem (hF.equilibrium.isOpen.mem_nhds hxU) fun y hy =>
      primitive_differentiableAt hF hC hy
  obtain ⟨ε, hε, h⟩ := pos_on_ray hfd (primitive_fderiv_differentiableAt hF hC hxU)
    (hC.critical x hx) hpos
  exact ⟨ε, hε, fun r hr => by simpa [hC.value x hx] using h r hr⟩

/-- No two core points carry second derivatives of opposite signs. -/
theorem no_opposite_signs (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x y : E3} (hx : x ∈ Γ) (hy : y ∈ Γ)
    {b c : E3} (hb : 0 < fderiv ℝ (fderiv ℝ Ψ) x b b)
    (hc : fderiv ℝ (fderiv ℝ Ψ) y c c < 0) : False := by
  obtain ⟨ε₁, hε₁, h₁⟩ := primitive_ray hF hC hx (σ := 1) (by simpa using hb)
  obtain ⟨ε₂, hε₂, h₂⟩ := primitive_ray hF hC hy (σ := -1) (by linarith)
  have hr₁ : ε₁ / 2 ∈ Ioo 0 ε₁ := ⟨half_pos hε₁, half_lt_self hε₁⟩
  have hr₂ : ε₂ / 2 ∈ Ioo 0 ε₂ := ⟨half_pos hε₂, half_lt_self hε₂⟩
  have hP₁ : x + (ε₁ / 2) • b ∉ Γ := fun h => by
    have := h₁ _ hr₁
    rw [hC.value _ h, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  have hP₂ : y + (ε₂ / 2) • c ∉ Γ := fun h => by
    have := h₂ _ hr₂
    rw [hC.value _ h, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  have hK : IsCompact ({x + (ε₁ / 2) • b, y + (ε₂ / 2) • c} : Set E3) :=
    (Set.toFinite _).isCompact
  have hKΓ : Disjoint ({x + (ε₁ / 2) • b, y + (ε₂ / 2) • c} : Set E3) Γ := by
    rw [disjoint_iff_forall_ne]
    rintro z (rfl | rfl) w hw rfl
    · exact hP₁ hw
    · exact hP₂ hw
  obtain ⟨t, ht, hdisj⟩ := Axial.eventually_disjoint_inside hF hK hKΓ
  have hdisj' := hdisj t ht le_rfl
  obtain ⟨r, hr, hl₁⟩ := Axial.exists_leaf_on_ray hF ht hx (v := b) hr₁.1.le fun hin =>
    disjoint_left.1 hdisj' (by simp) hin
  obtain ⟨r', hr', hl₂⟩ := Axial.exists_leaf_on_ray hF ht hy (v := c) hr₂.1.le fun hin =>
    disjoint_left.1 hdisj' (by simp) hin
  obtain ⟨ψ, -, -, hψ⟩ := hC.extended.regular.radial
  have e₁ := hψ _ hl₁.1
  have e₂ := hψ _ hl₂.1
  rw [hl₁.2] at e₁
  rw [hl₂.2] at e₂
  have p₁ := h₁ r ⟨hr.1, hr.2.trans hr₁.2⟩
  have p₂ := h₂ r' ⟨hr'.1, hr'.2.trans hr₂.2⟩
  rw [e₁] at p₁
  rw [e₂] at p₂
  linarith

/-- A nonnegative quadratic `2tb + t²c` forces `b = 0`. -/
theorem eq_zero_of_quadratic_nonneg {b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * c) : b = 0 := by
  have hc1 : 0 < c + 1 := by linarith
  set ε := 1 / (c + 1) with hε
  have hεpos : 0 < ε := by positivity
  have hεc : ε * c ≤ 1 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_one hc1]; linarith
  have h1 := h (-b * ε)
  have e : 2 * (-b * ε) * b + (-b * ε) ^ 2 * c = b ^ 2 * ε * (ε * c - 2) := by ring
  rw [e] at h1
  have h2 : b ^ 2 * ε * (ε * c - 2) ≤ b ^ 2 * ε * (-1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : b ^ 2 * ε ≤ 0 := by linarith
  have h4 : b ^ 2 ≤ 0 := by
    by_contra hb
    linarith [mul_pos (not_le.1 hb) hεpos]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h4 (sq_nonneg b))

/-- A semidefinite form vanishing at `v` kills `v`. -/
theorem eq_zero_of_semidefinite {Q : E3 →L[ℝ] E3 →L[ℝ] ℝ} {σ : ℝ}
    (hsymm : ∀ u w, Q u w = Q w u) (hsemi : ∀ u, 0 ≤ σ * Q u u) {v : E3}
    (hv : σ * Q v v = 0) (hσ : σ ≠ 0) : Q v = 0 := by
  ext1 w
  have hq : ∀ t : ℝ, 0 ≤ 2 * t * (σ * Q v w) + t ^ 2 * (σ * Q w w) := fun t => by
    have := hsemi (v + t • w)
    simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [hsymm w v] at this
    nlinarith [this, hv]
  have := eq_zero_of_quadratic_nonneg (hsemi w) hq
  rw [zero_apply]
  exact (mul_eq_zero.1 this).resolve_left hσ

theorem finrank_E3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin

/-- Rank plus kernel dimension of the Hessian. -/
theorem rank_add_ker (Ψ : E3 → ℝ) (x : E3) :
    primitiveRank Ψ x + Module.finrank ℝ (LinearMap.ker (primitiveHessian Ψ x).toLinearMap) = 3 := by
  unfold primitiveRank
  rw [LinearMap.finrank_range_add_finrank_ker, finrank_E3]

/-- A kernel vector bounds the rank by two. -/
theorem rank_le_two {Ψ : E3 → ℝ} {x k : E3} (hk : k ≠ 0) (hHk : primitiveHessian Ψ x k = 0) :
    primitiveRank Ψ x ≤ 2 := by
  have h1 : Module.finrank ℝ (ℝ ∙ k) = 1 := finrank_span_singleton hk
  have h2 : (ℝ ∙ k) ≤ LinearMap.ker (primitiveHessian Ψ x).toLinearMap := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact hHk
  have h3 := Submodule.finrank_mono h2
  have h4 := rank_add_ker Ψ x
  omega

/-- Two orthogonal nonzero kernel vectors bound the rank by one. -/
theorem rank_le_one {Ψ : E3 → ℝ} {x k v : E3} (hk : k ≠ 0) (hv : v ≠ 0)
    (hvk : inner ℝ v k = 0) (hHk : primitiveHessian Ψ x k = 0)
    (hHv : primitiveHessian Ψ x v = 0) : primitiveRank Ψ x ≤ 1 := by
  have hli : LinearIndependent ℝ ![v, k] := by
    rw [LinearIndependent.pair_iff]
    intro α β hαβ
    have hi := congrArg (fun z => inner ℝ v z) hαβ
    simp only [inner_add_right, real_inner_smul_right, hvk, mul_zero, add_zero,
      inner_zero_right] at hi
    have hvv : inner ℝ v v ≠ 0 := fun h0 => hv (inner_self_eq_zero.1 h0)
    have hα : α = 0 := (mul_eq_zero.1 hi).resolve_right hvv
    subst hα
    rw [zero_smul, zero_add] at hαβ
    exact ⟨rfl, (smul_eq_zero.1 hαβ).resolve_right hk⟩
  have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v, k])) = 2 := by
    rw [finrank_span_eq_card hli]; simp
  have h2 : Submodule.span ℝ (Set.range ![v, k]) ≤
      LinearMap.ker (primitiveHessian Ψ x).toLinearMap := by
    rw [Submodule.span_le]
    rintro z ⟨i, rfl⟩
    fin_cases i
    · exact hHv
    · exact hHk
  have h3 := Submodule.finrank_mono h2
  have h4 := rank_add_ker Ψ x
  omega

theorem exists_signature_of (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) :
    ∃ (d : ℕ) (σ : ℝ), HasPrimitiveSignature Γ K Ψ d σ := by
  obtain ⟨-, γ, L, -, hrange, -⟩ := hF.axis
  have hx₀ : γ 0 ∈ Γ := hrange ▸ ⟨0, rfl⟩
  have hU : ∀ x ∈ Γ, x ∈ U := fun x hx => core_subset hF hx
  have hg : ∀ x ∈ Γ, DifferentiableAt ℝ (gradient Ψ) x := fun x hx =>
    primitive_gradient_differentiableAt hF hC (hU x hx)
  have hf : ∀ x ∈ Γ, DifferentiableAt ℝ (fderiv ℝ Ψ) x := fun x hx =>
    primitive_fderiv_differentiableAt hF hC (hU x hx)
  have hinner : ∀ x ∈ Γ, ∀ u v : E3,
      inner ℝ u (primitiveHessian Ψ x v) = fderiv ℝ (fderiv ℝ Ψ) x v u := fun x hx u v =>
    inner_hessian (hg x hx) (hf x hx) u v
  -- one sign on the whole core
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ Γ, ∀ v, 0 ≤ σ * fderiv ℝ (fderiv ℝ Ψ) x v v := by
    by_cases hneg : ∃ y ∈ Γ, ∃ c, fderiv ℝ (fderiv ℝ Ψ) y c c < 0
    · obtain ⟨y, hy, c, hc⟩ := hneg
      refine ⟨-1, Or.inr rfl, fun x hx v => ?_⟩
      by_contra h
      exact no_opposite_signs hF hC hx hy (b := v) (by linarith [not_le.1 h]) hc
    · simp only [not_exists, not_and, not_lt] at hneg
      exact ⟨1, Or.inl rfl, fun x hx v => by simpa using hneg x hx v⟩
  obtain ⟨σ, hσ, hsemi⟩ := hsign
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  -- one rank on the whole core
  have hrank : ∀ x ∈ Γ, primitiveRank Ψ x = primitiveRank Ψ (γ 0) := by
    intro x hx
    have : x ∈ Set.range (fun v => Φ v (γ 0)) := by rw [hC.orbit _ hx₀]; exact hx
    obtain ⟨v, rfl⟩ := this
    exact (rank_transport hF hC (hU _ hx₀) v (hC.critical _ hx)).symm
  have hK : ∀ x ∈ Γ, K x ≠ 0 := fun x hx => hC.extended.action.nonzero x (hU x hx)
  refine ⟨primitiveRank Ψ (γ 0), σ, ⟨?_, hσ, hrank, ?_, ?_, ?_, ?_⟩⟩
  · have := rank_le_two (hK _ hx₀) (hessian_tangent hF hC hx₀)
    omega
  · intro x hx u v
    rw [hinner x hx, hinner x hx, primitive_symm hF hC (hU x hx)]
  · exact fun x hx => hessian_tangent hF hC hx
  · intro x hx v
    rw [hinner x hx]
    exact hsemi x hx v
  · intro hd x hx v hvK hv
    rw [hinner x hx]
    by_contra hneg
    have hzero : σ * fderiv ℝ (fderiv ℝ Ψ) x v v = 0 := le_antisymm (not_lt.1 hneg) (hsemi x hx v)
    have hQv := eq_zero_of_semidefinite (primitive_symm hF hC (hU x hx)) (hsemi x hx) hzero hσ0
    have hHv : primitiveHessian Ψ x v = 0 :=
      (hessian_eq_zero_iff (hg x hx) (hf x hx) v).2 hQv
    have := rank_le_one (hK x hx) hv hvK (hessian_tangent hF hC hx) hHv
    rw [hrank x hx, hd] at this
    omega

end Core

/-- One rank and one sign of the Hessian of the primitive on the whole core. -/
theorem exists_signature :
    ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
      IsAngularFilling U Γ B p s I →
        ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ : ℝ),
          HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
            ∃ (d : ℕ) (σ : ℝ), HasPrimitiveSignature Γ K Ψ d σ :=
  fun _ _ _ _ _ _ hF _ _ _ _ _ _ _ _ hC => exists_signature_of hF hC

end PrimitiveRank

end QS
