module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Calculus.ContDiff.RCLike

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Critical values of a real analytic function (step C2.2)

A real analytic function on a finite-dimensional space has at most
countably many critical values. Where all derivatives of positive order
vanish, the function is locally constant. Elsewhere some derivative of
order `n` vanishes and the next does not. Then the critical points lie
locally in a regular analytic hypersurface, and one argues by induction on
the dimension in its tangent hyperplane.
-/

open Set Filter Topology Module

namespace QS.AnalyticCriticalValues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} {x : E}

private theorem local_count {S : Set E}
    (h : ∀ x ∈ S, ∃ V ∈ 𝓝[S] x, (f '' V).Countable) :
    (f '' S).Countable := by
  refine (HereditarilyLindelofSpace.isLindelof S).induction_on
    (p := fun s => (f '' s).Countable) (fun _ _ sub h => h.mono (image_mono sub)) ?_ h
  intro T ht hc
  rw [sUnion_eq_biUnion, image_iUnion₂]
  exact ht.biUnion_iff.mpr hc

omit [FiniteDimensional ℝ E] in
private theorem flat (ha : AnalyticAt ℝ f x)
    (hz : ∀ n : ℕ, n ≠ 0 → iteratedFDeriv ℝ n f x = 0) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨p, r, hp⟩ := ha
  have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa [Pi.sub_def] using (continuousAt_id (x := x)).sub (continuousAt_const (y := x)) |>.tendsto
  have he : ∀ᶠ y in 𝓝 x, y - x ∈ Metric.eball 0 r := ht (Metric.eball_mem_nhds 0 hp.r_pos)
  filter_upwards [he] with y hy
  have hs := hp.hasSum hy
  rw [add_sub_cancel] at hs
  refine (hs.unique (hasSum_single 0 ?_)).trans (hp.coeff_zero _)
  intro n hn
  have h := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ => y - x)
  rw [hz n hn] at h
  simpa [nsmul_eq_mul] using h.symm

omit [FiniteDimensional ℝ E] in
/-- On a stratum where the derivative of order n vanishes and the next
does not, a scalar component of the former cuts out a hypersurface. -/
private theorem defining_function (ha : AnalyticAt ℝ f x) {n : ℕ}
    (hne : iteratedFDeriv ℝ (n + 1) f x ≠ 0) :
    ∃ g : E → ℝ, AnalyticAt ℝ g x ∧ fderiv ℝ g x ≠ 0 ∧
      ∀ y, iteratedFDeriv ℝ n f y = 0 → g y = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, iteratedFDeriv ℝ (n + 1) f x v ≠ 0 := by
    by_contra! h
    exact hne (ContinuousMultilinearMap.ext h)
  have han : AnalyticOnNhd ℝ f {x} := by simpa [AnalyticOnNhd] using ha
  have hd := han.iteratedFDeriv n x (mem_singleton x)
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ (Fin.tail v)
  refine ⟨L ∘ iteratedFDeriv ℝ n f, (L.analyticAt _).comp hd, ?_, ?_⟩
  · intro h
    rw [hd.differentiableAt.iteratedFDeriv_succ_apply_left'] at hv
    exact hv (congrArg (fun A : E →L[ℝ] ℝ => A (v 0)) h)
  · intro y hy
    simp [hy]

/-- Straighten `g = 0` by a map whose derivative at x is the identity.
Its inverse, restricted to the kernel, parametrizes the level locally. -/
private theorem parametrize (ha : AnalyticAt ℝ g x) (h : fderiv ℝ g x ≠ 0) :
    ∃ (K : Submodule ℝ E) (ψ : K → E), finrank ℝ K < finrank ℝ E ∧
      ∀ᶠ y in 𝓝 x, g y = 0 → ∃ z, AnalyticAt ℝ ψ z ∧ ψ z = y := by
  let L := fderiv ℝ g x
  let K := LinearMap.ker L.toLinearMap
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! he
    exact h (ContinuousLinearMap.ext he)
  let w := (L v)⁻¹ • v
  have hw : L w = 1 := by simp [w, hv]
  let F : E → E := fun y => y + (g y - L y) • w
  have hf : AnalyticAt ℝ F x :=
    analyticAt_id.add ((ha.sub (L.analyticAt x)).smul analyticAt_const)
  let I := ContinuousLinearEquiv.refl ℝ E
  have hD : HasFDerivAt F (I : E →L[ℝ] E) x := by
    have d : HasFDerivAt g L x := ha.differentiableAt.hasFDerivAt
    convert (hasFDerivAt_id x).add ((d.sub L.hasFDerivAt).smul_const w) using 1
    · rfl
    · ext y
      simp [I]
  have hs : HasStrictFDerivAt F (I : E →L[ℝ] E) x :=
    hD.fderiv ▸ hf.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph F
  have hx : x ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hinv := e.analyticAt_symm' (i := I) hx hf hD.fderiv
  refine ⟨K, e.symm ∘ K.subtypeL, Submodule.finrank_lt ?_, ?_⟩
  · intro ht
    exact hv (show v ∈ K by rw [ht]; trivial)
  · filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).eventually
      hinv.eventually_analyticAt] with y hy ha' hg
    have hK : e y ∈ K := by
      change L (y + (g y - L y) • w) = 0
      simp [map_smul, hw, hg]
    exact ⟨⟨e y, hK⟩, ha'.comp (f := K.subtypeL) (K.subtypeL.analyticAt ⟨e y, hK⟩), e.left_inv hy⟩

private def crit (f : E → ℝ) : Set E := {x | AnalyticAt ℝ f x ∧ fderiv ℝ f x = 0}

private theorem layer_count (n : ℕ)
    (ih : ∀ (K : Submodule ℝ E), finrank ℝ K < finrank ℝ E →
      ∀ φ : K → ℝ, (φ '' crit φ).Countable) :
    (f '' {x ∈ crit f | iteratedFDeriv ℝ n f x = 0 ∧
      iteratedFDeriv ℝ (n + 1) f x ≠ 0}).Countable := by
  apply local_count
  rintro x ⟨⟨ha, -⟩, -, hn⟩
  obtain ⟨g, hg, hd, hzero⟩ := defining_function ha hn
  obtain ⟨K, ψ, hdim, hψ⟩ := parametrize hg hd
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hψ),
    (ih K hdim (f ∘ ψ)).mono ?_⟩
  rintro _ ⟨y, ⟨⟨⟨hay, hdy⟩, hy, -⟩, him⟩, rfl⟩
  obtain ⟨z, hz, rfl⟩ := him (hzero y hy)
  refine ⟨z, ⟨hay.comp hz, ?_⟩, rfl⟩
  rw [fderiv_comp _ hay.differentiableAt hz.differentiableAt, hdy]
  simp

private theorem dim_count (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : finrank ℝ E < d) (f : E → ℝ) :
    (f '' crit f).Countable := by
  induction d generalizing E with
  | zero => omega
  | succ d ih =>
    let F := {x ∈ crit f | ∀ n : ℕ, n ≠ 0 → iteratedFDeriv ℝ n f x = 0}
    have hf : (f '' F).Countable := by
      apply local_count
      intro x hx
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (flat hx.1.1 hx.2),
        (countable_singleton (f x)).mono ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    have hc := countable_iUnion (fun n => layer_count (f := f) n
      (fun K hk φ => ih (hk.trans_le (Nat.le_of_lt_succ hd)) φ))
    refine (hf.union hc).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : x ∈ F
    · exact .inl (mem_image_of_mem f h)
    right
    have ex : ∃ n : ℕ, iteratedFDeriv ℝ (n + 1) f x ≠ 0 := by
      by_contra! h'
      apply h
      refine ⟨hx, ?_⟩
      rintro (_ | n) hn
      · contradiction
      · exact h' n
    classical
    refine mem_iUnion.mpr ⟨Nat.find ex, x, ⟨hx, ?_, Nat.find_spec ex⟩, rfl⟩
    have hpos : 0 < Nat.find ex := by
      apply Nat.pos_of_ne_zero
      intro h0
      have hne := Nat.find_spec ex
      rw [h0] at hne
      apply hne
      ext m
      rw [iteratedFDeriv_one_apply, hx.2]
      rfl
    have eq := not_ne_iff.mp (Nat.find_min ex (Nat.sub_lt hpos (by decide : 0 < 1)))
    rwa [Nat.sub_add_cancel hpos] at eq

/-- A real analytic function in finite dimensions has at most countably
many critical values. The given set need not be open. -/
public theorem countable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {f : E → ℝ}
    (h : AnalyticOnNhd ℝ f S) :
    (f '' {x ∈ S | fderiv ℝ f x = 0}).Countable :=
  (dim_count _ (Nat.lt_succ_self _) f).mono
    (image_mono (show {x ∈ S | fderiv ℝ f x = 0} ⊆ crit f from
      fun x hx => ⟨h x hx.1, hx.2⟩))

end QS.AnalyticCriticalValues
