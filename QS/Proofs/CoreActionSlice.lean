module

public import QS.Defs.CoreAction
import QS.Lib.Vector3
import QS.Proofs.CoreActionCongr
import QS.Proofs.CoreActionDense
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.ToIntervalMod

/-! The slice theorem for a smooth free circle action on an open subset
of `E3` (general, not about this project).

`exists_orbitProduct'`: every orbit has an orbit product `X (v, z) = Φ_v (x + L (r z))` inside
any open neighbourhood of the orbit. Here `L` spans a complement of `K x`, the inverse
function theorem at `(0, 0)` gives local injectivity, and compactness of the orbit (freeness)
separates the remaining times; the derivative at `(v, z)` is `DΦ_v` composed with the one at
`(0, z)`. -/

public section

namespace QS.CoreAction

open Set Filter Topology Metric
open scoped ContDiff

variable {U : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3}

/-! ### A complement of a nonzero vector -/

theorem bijective_of_injective_three {D : ℝ × ℝ × ℝ →L[ℝ] E3} (h : Function.Injective D) :
    Function.Bijective D := by
  refine ⟨h, ?_⟩
  have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E3 := by
    simp [Module.finrank_prod, finrank_euclideanSpace]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := D.toLinearMap)).1 h

theorem exists_complement {k : E3} (hk : k ≠ 0) :
    ∃ L : ℝ × ℝ →L[ℝ] E3, Function.Bijective (((1 : ℝ →L[ℝ] ℝ).smulRight k).coprod L) := by
  have hi : ∃ i : Fin 3, k i ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hk (E3.ext3 (by simp [hc 0]) (by simp [hc 1]) (by simp [hc 2]))
  obtain ⟨i, hki⟩ := hi
  -- the two other coordinate vectors
  let e : Fin 3 → E3 := fun j => EuclideanSpace.single j 1
  have key : ∀ u w : E3, (∀ s a b : ℝ, s • k + a • u + b • w = 0 → s = 0 ∧ a = 0 ∧ b = 0) →
      ∃ L : ℝ × ℝ →L[ℝ] E3, Function.Bijective (((1 : ℝ →L[ℝ] ℝ).smulRight k).coprod L) := by
    intro u w huw
    refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w, bijective_of_injective_three ?_⟩
    rw [injective_iff_map_eq_zero]
    rintro ⟨s, a, b⟩ hq
    have hq' : s • k + a • u + b • w = 0 := by
      simpa [add_assoc] using hq
    obtain ⟨h1, h2, h3⟩ := huw s a b hq'
    simp [h1, h2, h3]
  fin_cases i
  · refine key (e 1) (e 2) fun s a b h => ?_
    have h0 := congrArg (fun v : E3 => v 0) h
    have h1 := congrArg (fun v : E3 => v 1) h
    have h2 := congrArg (fun v : E3 => v 2) h
    simp [e] at h0 h1 h2 hki
    have hs : s = 0 := by
      rcases h0 with h0 | h0
      · exact h0
      · exact absurd h0 hki
    subst hs
    simp at h1 h2
    exact ⟨rfl, h1, h2⟩
  · refine key (e 0) (e 2) fun s a b h => ?_
    have h0 := congrArg (fun v : E3 => v 0) h
    have h1 := congrArg (fun v : E3 => v 1) h
    have h2 := congrArg (fun v : E3 => v 2) h
    simp [e] at h0 h1 h2 hki
    have hs : s = 0 := by
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd h1 hki
    subst hs
    simp at h0 h2
    exact ⟨rfl, h0, h2⟩
  · refine key (e 0) (e 1) fun s a b h => ?_
    have h0 := congrArg (fun v : E3 => v 0) h
    have h1 := congrArg (fun v : E3 => v 1) h
    have h2 := congrArg (fun v : E3 => v 2) h
    simp [e] at h0 h1 h2 hki
    have hs : s = 0 := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd h2 hki
    subst hs
    simp at h0 h1
    exact ⟨rfl, h0, h1⟩

/-! ### Derivatives of the slice map -/

theorem hasStrictFDerivAt_slice (hU : IsOpen U) (h : IsFreeCircleAction U Φ K) {x : E3}
    (hx : x ∈ U) (L : ℝ × ℝ →L[ℝ] E3) :
    HasStrictFDerivAt (fun q : ℝ × (ℝ × ℝ) => Φ q.1 (x + L q.2))
      (((1 : ℝ →L[ℝ] ℝ).smulRight (K x)).coprod L) (0, 0) := by
  have hUΦ : univ ×ˢ U ∈ 𝓝 ((0 : ℝ), x) := (isOpen_univ.prod hU).mem_nhds ⟨trivial, hx⟩
  have hstrict : HasStrictFDerivAt (Function.uncurry Φ)
      (fderiv ℝ (Function.uncurry Φ) (0, x)) (0, x) :=
    (h.smooth.contDiffAt hUΦ).hasStrictFDerivAt_fderiv (by simp)
  set D := fderiv ℝ (Function.uncurry Φ) (0, x)
  have hD : HasFDerivAt (Function.uncurry Φ) D (0, x) := hstrict.hasFDerivAt
  have ht : D (1, 0) = K x := by
    have h1 : HasDerivAt (fun t => Function.uncurry Φ (t, x)) (D (1, 0)) 0 := by
      have hpath : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : E3)) 0 :=
        HasDerivAt.prodMk (hasDerivAt_id' 0) (hasDerivAt_const 0 x)
      have := hD.comp_hasDerivAt (0 : ℝ) hpath
      simpa [Function.comp_def] using this
    have h2 := h.velocity x hx 0
    rw [h.zero x hx] at h2
    exact h1.unique h2
  have hs : ∀ v : E3, D (0, v) = v := by
    intro v
    have hg : HasFDerivAt (fun y : E3 => ((0 : ℝ), y))
        ((0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3)) x :=
      (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
    have h1 : HasFDerivAt (fun y => Function.uncurry Φ (0, y)) (D.comp ((0 : E3 →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ E3))) x := hD.comp x hg
    have heq : (fun y => Function.uncurry Φ (0, y)) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => h.zero y hy
    have h2 : HasFDerivAt (fun y => Function.uncurry Φ (0, y)) (ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq heq
    have := congrArg (fun T : E3 →L[ℝ] E3 => T v) (h1.unique h2)
    simpa using this
  have h0 : HasStrictFDerivAt (Function.uncurry Φ)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (K x)).coprod (ContinuousLinearMap.id ℝ E3)) (0, x) := by
    convert hstrict using 1
    refine ContinuousLinearMap.ext fun q => ?_
    obtain ⟨s, v⟩ := q
    have hq : ((s, v) : ℝ × E3) = s • ((1 : ℝ), (0 : E3)) + ((0 : ℝ), v) := by
      ext <;> simp
    calc (((1 : ℝ →L[ℝ] ℝ).smulRight (K x)).coprod (ContinuousLinearMap.id ℝ E3)) (s, v)
        = s • K x + v := by simp
      _ = D (s, v) := by rw [hq, map_add, map_smul, ht, hs]
  have hg : HasStrictFDerivAt (fun q : ℝ × (ℝ × ℝ) => (q.1, x + L q.2))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (L.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      ((0 : ℝ), (0 : ℝ × ℝ)) :=
    hasStrictFDerivAt_fst.prodMk
      (((L.hasStrictFDerivAt.comp ((0 : ℝ), (0 : ℝ × ℝ)) hasStrictFDerivAt_snd)).const_add x)
  have h0' : HasStrictFDerivAt (Function.uncurry Φ)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (K x)).coprod (ContinuousLinearMap.id ℝ E3))
      ((fun q : ℝ × (ℝ × ℝ) => (q.1, x + L q.2)) ((0 : ℝ), (0 : ℝ × ℝ))) := by
    simpa using h0
  have hcomp := h0'.comp ((0 : ℝ), (0 : ℝ × ℝ)) hg
  have hDL : (((1 : ℝ →L[ℝ] ℝ).smulRight (K x)).coprod (ContinuousLinearMap.id ℝ E3)).comp
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (L.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (K x)).coprod L :=
    ContinuousLinearMap.ext fun q => by simp
  rw [hDL] at hcomp
  exact hcomp

/-- The derivative of each time map is invertible. -/
theorem fderiv_time_bijective (hU : IsOpen U) (h : IsFreeCircleAction U Φ K) (t : ℝ) {y : E3}
    (hy : y ∈ U) : Function.Bijective (fderiv ℝ (Φ t) y) := by
  have hd : ∀ τ : ℝ, ∀ z ∈ U, DifferentiableAt ℝ (Φ τ) z := fun τ z hz =>
    ((IsFreeCircleAction.contDiffOn_apply h τ).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  have hty := IsFreeCircleAction.mapsTo h t hy
  have hev : (Φ (-t) ∘ Φ t) =ᶠ[𝓝 y] id := by
    filter_upwards [hU.mem_nhds hy] with z hz
    simp only [Function.comp_apply, id]
    rw [← h.add z hz, neg_add_cancel, h.zero z hz]
  have hcomp : (fderiv ℝ (Φ (-t)) (Φ t y)).comp (fderiv ℝ (Φ t) y) = ContinuousLinearMap.id ℝ E3 := by
    rw [← fderiv_comp y (hd _ _ hty) (hd _ _ hy), hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (Φ t) y) := by
    intro a b hab
    have := congrArg (fderiv ℝ (Φ (-t)) (Φ t y)) hab
    simpa [← ContinuousLinearMap.comp_apply, hcomp] using this
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

theorem contDiffOn_slice (_hU : IsOpen U) (h : IsFreeCircleAction U Φ K) (x : E3)
    (L : ℝ × ℝ →L[ℝ] E3) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => Φ q.1 (x + L q.2)) {q | x + L q.2 ∈ U} :=
  h.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => (q.1, x + L q.2))).contDiffOn
    (fun _ hq => ⟨trivial, hq⟩)

theorem isOpen_slice_domain (hU : IsOpen U) (x : E3) (L : ℝ × ℝ →L[ℝ] E3) :
    IsOpen {q : ℝ × (ℝ × ℝ) | x + L q.2 ∈ U} :=
  hU.preimage (by fun_prop)

/-- The derivative at `(t, z)` is `DΦ_t` after the derivative at `(0, z)`. -/
theorem fderiv_slice_shift (hU : IsOpen U) (h : IsFreeCircleAction U Φ K) {x : E3}
    (L : ℝ × ℝ →L[ℝ] E3) (t : ℝ) {z : ℝ × ℝ} (hz : x + L z ∈ U) :
    fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => Φ q.1 (x + L q.2)) (t, z) =
      (fderiv ℝ (Φ t) (Φ 0 (x + L z))).comp
        (fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => Φ q.1 (x + L q.2)) (0, z)) := by
  set G : ℝ × (ℝ × ℝ) → E3 := fun q => Φ q.1 (x + L q.2) with hG
  have hΩo := isOpen_slice_domain hU x L
  have hGs : ContDiffOn ℝ ∞ G {q | x + L q.2 ∈ U} := contDiffOn_slice hU h x L
  have hmem : ((0 : ℝ), z) ∈ {q : ℝ × (ℝ × ℝ) | x + L q.2 ∈ U} := hz
  have hGd : DifferentiableAt ℝ G (0, z) :=
    (hGs.contDiffAt (hΩo.mem_nhds hmem)).differentiableAt (by simp)
  have hΦd : DifferentiableAt ℝ (Φ t) (G (0, z)) :=
    ((IsFreeCircleAction.contDiffOn_apply h t).contDiffAt
      (hU.mem_nhds (IsFreeCircleAction.mapsTo h 0 hz))).differentiableAt (by simp)
  have hev : (fun q => G (q + (t, 0))) =ᶠ[𝓝 ((0 : ℝ), z)] (Φ t ∘ G) := by
    filter_upwards [hΩo.mem_nhds hmem] with q hq
    simp only [hG, Function.comp_apply, Prod.fst_add, Prod.snd_add, add_zero]
    rw [add_comm q.1 t, h.add _ hq]
  have h1 : fderiv ℝ (fun q => G (q + (t, 0))) ((0 : ℝ), z) = fderiv ℝ G (t, z) := by
    rw [fderiv_comp_add_right]
    simp
  rw [← h1, hev.fderiv_eq, fderiv_comp _ hΦd hGd]

theorem periodic_action (h : IsFreeCircleAction U Φ K) {y : E3} (hy : y ∈ U) (τ : ℝ) (k : ℤ) :
    Φ (τ + k * (2 * Real.pi)) y = Φ τ y := by
  rw [h.add y hy, (h.free y hy _).2 ⟨k, by ring⟩]

theorem exists_reduce (a v : ℝ) :
    ∃ k : ℤ, ∃ τ ∈ Ico a (a + 2 * Real.pi), v = τ + k * (2 * Real.pi) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨toIcoDiv hp a v, toIcoMod hp a v, toIcoMod_mem_Ico hp a v, ?_⟩
  have := self_sub_toIcoMod_eq_mul hp a v
  linarith

theorem exists_small_of_compact {F : Type*} [NormedAddCommGroup F] {C : Set ℝ} (hC : IsCompact C)
    {S : Set (ℝ × F)} (hS : IsOpen S) (hCS : ∀ τ ∈ C, (τ, (0 : F)) ∈ S) :
    ∃ δ > 0, ∀ τ ∈ C, ∀ z : F, ‖z‖ < δ → (τ, z) ∈ S := by
  have hK : IsCompact (C ×ˢ ({0} : Set F)) := hC.prod isCompact_singleton
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hS (by
    rintro ⟨τ, w⟩ ⟨hτ, hw⟩
    simp only [mem_singleton_iff] at hw
    subst hw
    exact hCS τ hτ)
  refine ⟨δ, hδ, fun τ hτ z hz => hsub ?_⟩
  rw [mem_thickening_iff]
  refine ⟨(τ, 0), ⟨hτ, rfl⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
  exact hz

theorem norm_lt_one_of_mem_solidCover {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) : ‖u.2‖ < 1 := by
  have hu' : u.2.1 ^ 2 + u.2.2 ^ 2 < 1 := hu
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_lt (abs_lt.2 ⟨?_, ?_⟩) (abs_lt.2 ⟨?_, ?_⟩) <;>
    nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2, sq_nonneg (u.2.1 + 1), sq_nonneg (u.2.1 - 1),
      sq_nonneg (u.2.2 + 1), sq_nonneg (u.2.2 - 1)]

theorem isOpen_solidCover : IsOpen solidCover :=
  isOpen_lt (by fun_prop) continuous_const

/-! ### The slice theorem -/

/-- **Slice theorem.** Every orbit of a smooth free circle action on an open subset of `E3` has an
orbit product inside any open neighbourhood of the orbit. -/
theorem exists_orbitProduct' (U : Set E3) (Φ : ℝ → E3 → E3) (K : E3 → E3) (hU : IsOpen U)
    (h : IsFreeCircleAction U Φ K) (x : E3) (hx : x ∈ U) (N : Set E3) (hN : IsOpen N)
    (hxN : ∀ v : ℝ, Φ v x ∈ N) :
    ∃ X : ℝ × ℝ × ℝ → E3, IsOrbitProduct U Φ x X ∧ X '' solidCover ⊆ N := by
  obtain ⟨L, hLb⟩ := exists_complement (h.nonzero x hx)
  set D := ((1 : ℝ →L[ℝ] ℝ).smulRight (K x)).coprod L with hD
  set G : ℝ × (ℝ × ℝ) → E3 := fun q => Φ q.1 (x + L q.2) with hG
  set Ω : Set (ℝ × (ℝ × ℝ)) := {q | x + L q.2 ∈ U} with hΩ
  have hΩo : IsOpen Ω := isOpen_slice_domain hU x L
  have hGs : ContDiffOn ℝ ∞ G Ω := contDiffOn_slice hU h x L
  have hGc : ContinuousOn G Ω := hGs.continuousOn
  have hx0 : x + L 0 = x := by simp
  -- local injectivity at `(0, 0)` (inverse function theorem)
  have hstr := hasStrictFDerivAt_slice hU h hx L
  set De := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hLb.1)
    (LinearMap.range_eq_top.2 hLb.2) with hDe
  have hstr' : HasStrictFDerivAt G (De : ℝ × ℝ × ℝ →L[ℝ] E3) (0, 0) := by
    rw [hDe, ContinuousLinearEquiv.coe_ofBijective]
    exact hstr
  have hPs := hstr'.mem_toOpenPartialHomeomorph_source
  obtain ⟨ε, hε, hεP⟩ := Metric.isOpen_iff.1 (hstr'.toOpenPartialHomeomorph G).open_source _ hPs
  have hinj : InjOn G (ball 0 ε) := by
    intro a ha b hb hab
    exact (hstr'.toOpenPartialHomeomorph G).injOn (hεP ha) (hεP hb) hab
  -- invertible derivative on a small section
  have hDe_mem : fderiv ℝ G (0, 0) ∈
      range (fun e : (ℝ × ℝ × ℝ) ≃L[ℝ] E3 => (e : ℝ × ℝ × ℝ →L[ℝ] E3)) :=
    ⟨De, hstr'.hasFDerivAt.fderiv.symm⟩
  have hcont : ContinuousAt (fun z : ℝ × ℝ => fderiv ℝ G (0, z)) 0 := by
    have h0 : ((0 : ℝ), (0 : ℝ × ℝ)) ∈ Ω := by simp [hΩ, hx]
    exact ((hGs.continuousOn_fderiv_of_isOpen hΩo (by simp)).continuousAt (hΩo.mem_nhds h0)).comp
      (by fun_prop : ContinuousAt (fun z : ℝ × ℝ => ((0 : ℝ), z)) 0)
  obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.eventually_nhds_iff.1
    (hcont.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds hDe_mem))
  -- other times are separated from the identity
  set η := min ε Real.pi with hη
  have hη0 : 0 < η := lt_min hε Real.pi_pos
  set C := Icc (-Real.pi) Real.pi ∩ {τ | η ≤ |τ|} with hC
  have hCc : IsCompact C := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  set F₁ : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) → E3 := fun p => G (p.1, p.2.1) - (x + L p.2.2) with hF₁
  set Ω₁ : Set (ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) := {p | x + L p.2.1 ∈ U} with hΩ₁
  have hΩ₁o : IsOpen Ω₁ := hU.preimage (by fun_prop)
  have hF₁c : ContinuousOn F₁ Ω₁ :=
    (hGc.comp (by fun_prop : Continuous fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => (p.1, p.2.1)).continuousOn
      (fun p hp => hp)).sub (by fun_prop)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := exists_small_of_compact hCc
    (hF₁c.isOpen_inter_preimage hΩ₁o isOpen_compl_singleton) (fun τ hτ => by
      refine ⟨by simp [hΩ₁, hx], ?_⟩
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, hF₁, hG, Prod.snd_zero,
        Prod.fst_zero, map_zero, add_zero]
      intro hfix
      obtain ⟨k, hk⟩ := (h.free x hx τ).1 (sub_eq_zero.1 hfix)
      obtain ⟨⟨hτ1, hτ2⟩, hτ3⟩ := hτ
      have hπ := Real.pi_pos
      simp only [mem_ofPred_eq] at hτ3
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
        nlinarith
      · subst hk0
        have hτ0 : τ = 0 := by simpa using hk
        rw [hτ0, abs_zero] at hτ3
        linarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        nlinarith)
  -- the orbit tube lies in `N`
  obtain ⟨δ₂, hδ₂, hb₂⟩ := exists_small_of_compact (isCompact_Icc (a := 0) (b := 2 * Real.pi))
    (hGc.isOpen_inter_preimage hΩo hN) (fun τ _ => ⟨by simp [hΩ, hx], by simpa [hG] using hxN τ⟩)
  -- the radius
  set r := min (min ε δ₁) (min δ₂ δ₃) / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by
    have := min_le_left (min ε δ₁) (min δ₂ δ₃)
    have := min_le_left ε δ₁
    linarith
  have hrδ₁ : r < δ₁ := by
    have := min_le_left (min ε δ₁) (min δ₂ δ₃)
    have := min_le_right ε δ₁
    linarith
  have hrδ₂ : r < δ₂ := by
    have := min_le_right (min ε δ₁) (min δ₂ δ₃)
    have := min_le_left δ₂ δ₃
    linarith
  have hrδ₃ : r < δ₃ := by
    have := min_le_right (min ε δ₁) (min δ₂ δ₃)
    have := min_le_right δ₂ δ₃
    linarith
  have hsmall : ∀ u ∈ solidCover, ‖r • u.2‖ < r := by
    intro u hu
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    have := norm_lt_one_of_mem_solidCover hu
    nlinarith
  have hU' : ∀ u ∈ solidCover, x + L (r • u.2) ∈ U := fun u hu =>
    (hb₂ 0 ⟨le_refl _, by positivity⟩ _ ((hsmall u hu).trans hrδ₂)).1
  -- the product
  set S : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (r • ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hS
  have hSapp : ∀ u : ℝ × ℝ × ℝ, S u = (u.1, r • u.2) := fun u => by simp [hS]
  have hSb : Function.Bijective S := by
    constructor
    · intro u w huw
      rw [hSapp, hSapp, Prod.mk.injEq] at huw
      exact Prod.ext huw.1 (smul_right_injective _ hr0.ne' huw.2)
    · intro w
      refine ⟨(w.1, r⁻¹ • w.2), ?_⟩
      rw [hSapp, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  set X : ℝ × ℝ × ℝ → E3 := G ∘ S with hX
  have hXapp : ∀ u, X u = Φ u.1 (x + L (r • u.2)) := fun u => by simp [hX, hG, hSapp]
  have hSmaps : MapsTo S solidCover Ω := fun u hu => by
    simp only [mem_ofPred_eq, hΩ, hSapp]
    exact hU' u hu
  have hXs : ContDiffOn ℝ ∞ X solidCover := hGs.comp S.contDiff.contDiffOn hSmaps
  have hXd : ∀ u ∈ solidCover, Function.Bijective (fderiv ℝ X u) := by
    intro u hu
    have hGd : DifferentiableAt ℝ G (S u) :=
      (hGs.contDiffAt (hΩo.mem_nhds (hSmaps hu))).differentiableAt (by simp)
    rw [hX, fderiv_comp u hGd S.differentiableAt, S.fderiv, hSapp,
      fderiv_slice_shift hU h L u.1 (hU' u hu)]
    refine ((fderiv_time_bijective hU h u.1 (IsFreeCircleAction.mapsTo h 0 (hU' u hu))).comp
      ?_).comp hSb
    obtain ⟨e, he⟩ := hb₃ (show dist (r • u.2) 0 < δ₃ by
      rw [dist_zero_right]; exact (hsmall u hu).trans hrδ₃)
    rw [← he]
    exact e.bijective
  refine ⟨X, ⟨hXs, ?_, ?_, ?_, hXd, ?_, ?_⟩, ?_⟩
  · -- open image
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, hu, rfl⟩
    have hXa : HasStrictFDerivAt X (fderiv ℝ X u) u :=
      (hXs.contDiffAt (isOpen_solidCover.mem_nhds hu)).hasStrictFDerivAt_fderiv (by simp)
    set Eu := ContinuousLinearEquiv.ofBijective (fderiv ℝ X u)
      (LinearMap.ker_eq_bot.2 (hXd u hu).1) (LinearMap.range_eq_top.2 (hXd u hu).2) with hEu
    have hXa' : HasStrictFDerivAt X (Eu : ℝ × ℝ × ℝ →L[ℝ] E3) u := by
      rw [hEu, ContinuousLinearEquiv.coe_ofBijective]
      exact hXa
    rw [← hXa'.map_nhds_eq_of_equiv]
    exact image_mem_map (isOpen_solidCover.mem_nhds hu)
  · -- inside `U`
    rintro _ ⟨u, hu, rfl⟩
    rw [hXapp]
    exact IsFreeCircleAction.mapsTo h _ (hU' u hu)
  · -- base point
    rw [hXapp]
    show Φ 0 (x + L (r • (0 : ℝ × ℝ))) = x
    rw [smul_zero, map_zero, add_zero, h.zero x hx]
  · -- fibers
    intro u hu w hw
    have hyu := hU' u hu
    have hyw := hU' w hw
    constructor
    · intro huw
      rw [hXapp, hXapp] at huw
      obtain ⟨k, τ, hτ, hτk⟩ := exists_reduce (-Real.pi) (u.1 - w.1)
      -- `Φ_τ` maps the first section point to the second
      have h1 : Φ τ (x + L (r • u.2)) = x + L (r • w.2) := by
        have e1 : Φ (u.1 - w.1) (x + L (r • u.2)) = x + L (r • w.2) := by
          have := congrArg (Φ (-w.1)) huw
          rw [← h.add _ hyu, ← h.add _ hyw, neg_add_cancel, h.zero _ hyw] at this
          rw [sub_eq_neg_add]
          exact this
        rw [← e1, hτk, periodic_action h hyu]
      have hτη : |τ| < η := by
        by_contra hle
        have hτC : τ ∈ C := ⟨⟨hτ.1, by linarith [hτ.2]⟩, not_lt.1 hle⟩
        have hz : ‖((r • u.2, r • w.2) : (ℝ × ℝ) × (ℝ × ℝ))‖ < δ₁ := by
          rw [Prod.norm_def]
          exact max_lt ((hsmall u hu).trans hrδ₁) ((hsmall w hw).trans hrδ₁)
        have := (hb₁ τ hτC _ hz).2
        simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, hF₁, hG] at this
        exact this (sub_eq_zero.2 h1)
      have hmem1 : ((τ, r • u.2) : ℝ × (ℝ × ℝ)) ∈ ball 0 ε := by
        rw [mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
        exact max_lt (hτη.trans_le (min_le_left _ _)) ((hsmall u hu).trans hrε)
      have hmem2 : (((0 : ℝ), r • w.2) : ℝ × (ℝ × ℝ)) ∈ ball 0 ε := by
        rw [mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, abs_zero]
        exact max_lt hε ((hsmall w hw).trans hrε)
      have heq := hinj hmem1 hmem2 (by simp only [hG]; rw [h1, h.zero _ hyw])
      rw [Prod.mk.injEq] at heq
      refine ⟨smul_right_injective _ hr0.ne' heq.2, k, ?_⟩
      rw [hτk, heq.1, zero_add]
    · rintro ⟨h2, k, hk⟩
      rw [hXapp, hXapp, h2, show u.1 = w.1 + k * (2 * Real.pi) by linarith,
        periodic_action h (h2 ▸ hyu)]
  · -- equivariance
    intro z hz v t
    rw [hXapp, hXapp]
    have hz' : (v, z) ∈ solidCover := hz
    rw [add_comm v t, h.add _ (hU' (v, z) hz')]
  · -- inside `N`
    rintro _ ⟨u, hu, rfl⟩
    rw [hXapp]
    obtain ⟨k, τ, hτ, hτk⟩ := exists_reduce 0 u.1
    rw [hτk, periodic_action h (hU' u hu)]
    have := (hb₂ τ ⟨hτ.1, by linarith [hτ.2]⟩ _ ((hsmall u hu).trans hrδ₂)).2
    simpa [hG] using this

end QS.CoreAction
