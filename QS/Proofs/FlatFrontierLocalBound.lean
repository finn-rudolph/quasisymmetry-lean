module

public import QS.Proofs.FlatFrontierSlopeFamily
import QS.Proofs.FlatFrontierEstimatesRules
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A single uniform estimate assembled from a different identity near each point.
There is no lower bound on the width of the neighbourhoods. -/

public section

namespace QS.FrontierStrip

open Set Filter Topology FlatCollar
open scoped ContDiff

abbrev Domain := ℝ × ℝ × ℝ

theorem strip_coefficient {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    {c : P × Domain → ℂ}
    (hs : ∀ p : P, ∀ y ∈ strip ε, ContDiffAt ℝ ∞ c (p,y))
    (hm : ∀ p : P, ∀ y ∈ strip ε, c (p,y+(0,L,0)) = c (p,y))
    (hφ : ∀ p : P, ∀ y ∈ strip ε, c (p,y+(0,0,2*Real.pi)) = c (p,y))
    (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ K, ∀ y ∈ strip ε, ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i (fun z => c (p,z)) y‖ ≤ B := by
  let Q := Icc 0 ε ×ˢ (Icc 0 L ×ˢ Icc 0 (2*Real.pi))
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,h⟩ := slice_bound (hK.prod hQ) (f := c)
    (fun z hz => hs _ _ ⟨hz.2.1,trivial⟩) j
  refine ⟨max B 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun p hp y hy i hi => ?_⟩
  have hc : ∀ z ∈ strip ε, ContDiffAt ℝ ∞ (fun w => c (p,w)) z := fun z hz =>
    (hs p z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨m,hm',φ,hφ',he⟩ := strip_periodic hε hL hc (hm p) (hφ p) i hy
  rw [he]
  exact (h p (y.1,m,φ) ⟨hp,hy.1,hm',hφ'⟩ i hi).trans (le_max_left _ _)

theorem product_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {x : E} (i : ℕ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) {K A : ℝ}
    (hK : ∀ l ≤ i, ‖iteratedFDeriv ℝ l f x‖ ≤ K) (hA : ∀ l ≤ i, ‖iteratedFDeriv ℝ l g x‖ ≤ A) :
    ‖iteratedFDeriv ℝ i (f * g) x‖ ≤ 2 ^ i * (K * A) := by
  refine (norm_iteratedFDeriv_mul_le_at i hf hg).trans ?_
  have hsum : ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) = 2 ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  rw [← hsum,Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl' : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hK l hl') (hA (i - l) (Nat.sub_le _ _))
    (norm_nonneg _) hK0) (Nat.cast_nonneg _)

theorem local_bound {d : FlatCollar} (hv : d.Valid) {ε : ℝ}
    {S : Set (Set ℝ × Signal)} {a f : Signal} {J : Set ℝ} (hS : d.BoundOn 1 S)
    (ha : d.Bound 1 {a}) (hε : ε ∈ Ioc 0 d.ε)
    {c : Plane × Domain → ℂ}
    (hs : ∀ p : Plane, ∀ y ∈ strip ε, ContDiffAt ℝ ∞ c (p,y))
    (hm : ∀ p : Plane, ∀ y ∈ strip ε, c (p,y+(0,d.L,0)) = c (p,y))
    (hφ : ∀ p : Plane, ∀ y ∈ strip ε, c (p,y+(0,0,2*Real.pi)) = c (p,y))
    (he : ∀ y ∈ strip ε, y.1 ∈ J → ∃ p ∈ square, ∃ s ∈ S, y.1 ∈ s.1 ∧
      f =ᶠ[𝓝 y] (fun z => c (p,z)) * s.2 + a) :
    d.BoundOn 1 {(J,f)} := by
  obtain ⟨⟨η,hη,hs'⟩,hb⟩ := hS
  obtain ⟨⟨δ,hδ,ha'⟩,hd⟩ := ha
  have h₀ := min_mem_Ioc hε (min_mem_Ioc hη hδ)
  have hx {y} (hy : y ∈ strip (min ε (min η δ))) (p : Plane) :
      ContDiffAt ℝ ∞ (fun z => c (p,z)) y :=
    (hs p _ (strip_mono (min_le_left _ _) hy)).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hy' {y} (hy : y ∈ strip (min ε (min η δ))) :=
    ha' a rfl y (strip_mono ((min_le_right _ _).trans (min_le_right _ _)) hy)
  have hz {y} (hy : y ∈ strip (min ε (min η δ))) {s} (hs : s ∈ S) (h : y.1 ∈ s.1) :=
    hs' s hs y (strip_mono ((min_le_right _ _).trans (min_le_left _ _)) hy) h
  constructor
  · refine ⟨_,h₀,?_⟩
    rintro _ rfl y hy hJ
    obtain ⟨p,-,s,hs₁,hy₁,h⟩ := he y (strip_mono (min_le_left _ _) hy) hJ
    exact (((hx hy p).mul (hz hy hs₁ hy₁)).add (hy' hy)).congr_of_eventuallyEq h
  · intro j γ h0 h1 hk
    have hc : IsCompact square := isCompact_Icc.prod isCompact_Icc
    obtain ⟨K,hK,hcoeff⟩ := strip_coefficient hc hε.1 hv.length hs hm hφ j
    obtain ⟨A,hA,u,hu,ha₀⟩ := hd j γ h0 h1 hk
    obtain ⟨B,hB,v,hv',hb₀⟩ := hb j γ h0 h1 hk
    refine ⟨2 ^ j * (K * B) + A,by positivity,_,min_mem_Ioc h₀ (min_mem_Ioc hu hv'),?_⟩
    rintro τ hτ _ rfl y hy hJ i hi
    have hy₀ := strip_mono (mem_Ioc_of_min_left hτ).2 hy
    have hyε := strip_mono (min_le_left _ _) hy₀
    obtain ⟨p,hp,s,hs₁,hy₁,h⟩ := he y hyε hJ
    have haτ := mem_Ioc_of_min_left (mem_Ioc_of_min_right hτ)
    have hbτ := mem_Ioc_of_min_right (mem_Ioc_of_min_right hτ)
    have hF := d.F_nonneg_of_valid hv τ ⟨haτ.1,haτ.2.trans hu.2⟩
    have hc' := hx hy₀ p
    have hs'' := hz hy₀ hs₁ hy₁
    have hp' := product_bound i hc' hs'' (fun l hl => hcoeff p hp y hyε l (hl.trans hi))
      (fun l hl => hb₀ τ hbτ s hs₁ y hy hy₁ l (hl.trans hi))
    change ‖iteratedFDeriv ℝ i f y‖ ≤ _
    rw [(h.iteratedFDeriv ℝ i).eq_of_nhds,
      iteratedFDeriv_add_apply (f := (fun z => c (p,z)) * s.2) (contDiffAt_infty.mp (hc'.mul hs'') i)
        (contDiffAt_infty.mp (hy' hy₀) i)]
    refine (norm_add_le _ _).trans ((add_le_add hp' (ha₀ τ haτ a rfl y hy i hi)).trans ?_)
    rw [add_mul,mul_assoc (2 ^ j : ℝ),mul_assoc K]
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) (by positivity)) _

end QS.FrontierStrip
