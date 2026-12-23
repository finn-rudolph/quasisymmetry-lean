module

public import QS.Statements.FlatFrontierEstimates
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Closure rules 1, 2 and 5 of `FlatFrontierEstimates`, for an arbitrary collar.
They read only the slab sizes `d.F` and the width `d.ε`: rules 1 and 5 hold for every `F`,
the product rule needs `0 ≤ F`, the weakening `F ≤ 1` on short slabs.
All proofs are the Leibniz rule at a point where both factors are smooth. -/

namespace QS.FlatCollar

open scoped ContDiff
open Set

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Leibniz bound at a single point where both factors are smooth. -/
public theorem norm_iteratedFDeriv_mul_le_at {f g : E → ℂ} {x : E} (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ‖iteratedFDeriv ℝ n (f * g) x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨u, hu, hfu⟩ := (contDiffAt_infty.mp hf n).contDiffOn le_rfl (by simp)
  obtain ⟨v, hv, hgv⟩ := (contDiffAt_infty.mp hg n).contDiffOn le_rfl (by simp)
  obtain ⟨t, ht, hto, hxt⟩ := mem_nhds_iff.mp (Filter.inter_mem hu hv)
  have hft : ContDiffOn ℝ n f t := hfu.mono fun z hz => (ht hz).1
  have hgt : ContDiffOn ℝ n g t := hgv.mono fun z hz => (ht hz).2
  have key := norm_iteratedFDerivWithin_mul_le hft hgt hto.uniqueDiffOn hxt le_rfl
  have e : ∀ (i : ℕ) (h : E → ℂ), iteratedFDerivWithin ℝ i h t x = iteratedFDeriv ℝ i h x :=
    fun i h => iteratedFDerivWithin_of_isOpen i hto hxt
  simp only [e] at key
  exact key

/-- Sum of a binomial row, in ℝ. -/
theorem sum_choose_real (i : ℕ) :
    ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) = 2 ^ i := by
  exact_mod_cast Nat.sum_range_choose i

/-- A Leibniz bound with a bounded factor and a factor bounded by `A`. -/
public theorem norm_iteratedFDeriv_mul_le_of_bounds {f g : E → ℂ} {x : E} (i : ℕ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) {K A : ℝ}
    (hK : ∀ l ≤ i, ‖iteratedFDeriv ℝ l f x‖ ≤ K) (hA : ∀ l ≤ i, ‖iteratedFDeriv ℝ l g x‖ ≤ A) :
    ‖iteratedFDeriv ℝ i (f * g) x‖ ≤ 2 ^ i * (K * A) := by
  refine (norm_iteratedFDeriv_mul_le_at i hf hg).trans ?_
  rw [← sum_choose_real, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl' : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hK l hl') (hA (i - l) (Nat.sub_le _ _))
    (norm_nonneg _) hK0) (Nat.cast_nonneg _)

/-- The derivative in a fixed direction costs one order and the length of the direction. -/
public theorem norm_iteratedFDeriv_fderiv_apply_le {f : E → ℂ} {x : E} (i : ℕ) (w : E)
    (hf : ContDiffAt ℝ ∞ f x) :
    ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ f y w) x‖ ≤
      ‖w‖ * ‖iteratedFDeriv ℝ (i + 1) f x‖ := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have eq : (fun y => fderiv ℝ f y w) = ContinuousLinearMap.apply ℝ ℂ w ∘ fderiv ℝ f := by
    funext y; simp
  rw [eq, (ContinuousLinearMap.apply ℝ ℂ w).iteratedFDeriv_comp_left hd (by simp),
    ← norm_iteratedFDeriv_fderiv]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun L => ?_
  rw [ContinuousLinearMap.apply_apply, mul_comm]
  exact L.le_opNorm w

/-- Smoothness of a fixed directional derivative. -/
public theorem contDiffAt_fderiv_apply {f : E → ℂ} {x : E} (w : E) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y w) x :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

end Local

public theorem strip_mono {a b : ℝ} (h : a ≤ b) : strip a ⊆ strip b :=
  fun _ hy => ⟨⟨hy.1.1, hy.1.2.trans h⟩, hy.2⟩

public theorem min_mem_Ioc {a b ε : ℝ} (ha : a ∈ Ioc 0 ε) (hb : b ∈ Ioc 0 ε) : min a b ∈ Ioc 0 ε :=
  ⟨lt_min ha.1 hb.1, (min_le_left _ _).trans ha.2⟩

public theorem mem_Ioc_of_min_left {a b τ : ℝ} (h : τ ∈ Ioc 0 (min a b)) : τ ∈ Ioc 0 a :=
  ⟨h.1, h.2.trans (min_le_left _ _)⟩

public theorem mem_Ioc_of_min_right {a b τ : ℝ} (h : τ ∈ Ioc 0 (min a b)) : τ ∈ Ioc 0 b :=
  ⟨h.1, h.2.trans (min_le_right _ _)⟩

/-! ### Rule 1 for signals -/

/-- Rule 1, sums. Holds for every exponent. -/
public theorem bound_add (d : FlatCollar) (k : ℝ) (S T : Set Signal)
    (hS : d.Bound k S) (hT : d.Bound k T) : d.Bound k (Set.image2 (· + ·) S T) := by
  obtain ⟨⟨η₁, hη₁, s₁⟩, b₁⟩ := hS
  obtain ⟨⟨η₂, hη₂, s₂⟩, b₂⟩ := hT
  have hs : ∀ f ∈ S, ∀ g ∈ T, ∀ y ∈ strip (min η₁ η₂), ContDiffAt ℝ ∞ (f + g) y :=
    fun f hf g hg y hy => (s₁ f hf y (strip_mono (min_le_left _ _) hy)).add
      (s₂ g hg y (strip_mono (min_le_right _ _) hy))
  refine ⟨⟨min η₁ η₂, min_mem_Ioc hη₁ hη₂, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩ y hy
    exact hs f hf g hg y hy
  · intro j γ h0 h1 hk
    obtain ⟨C₁, hC₁, ε₁, hε₁, B₁⟩ := b₁ j γ h0 h1 hk
    obtain ⟨C₂, hC₂, ε₂, hε₂, B₂⟩ := b₂ j γ h0 h1 hk
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, min (min η₁ η₂) (min ε₁ ε₂),
      min_mem_Ioc (min_mem_Ioc hη₁ hη₂) (min_mem_Ioc hε₁ hε₂), ?_⟩
    rintro τ hτ _ ⟨f, hf, g, hg, rfl⟩ y hy i hi
    have hτ₀ := mem_Ioc_of_min_left hτ
    have hτ₁ := mem_Ioc_of_min_left (mem_Ioc_of_min_right hτ)
    have hτ₂ := mem_Ioc_of_min_right (mem_Ioc_of_min_right hτ)
    have hy₁ : y ∈ strip η₁ := strip_mono (hτ₀.2.trans (min_le_left _ _)) hy
    have hy₂ : y ∈ strip η₂ := strip_mono (hτ₀.2.trans (min_le_right _ _)) hy
    rw [iteratedFDeriv_add_apply (contDiffAt_infty.mp (s₁ f hf y hy₁) i)
      (contDiffAt_infty.mp (s₂ g hg y hy₂) i), add_mul]
    exact (norm_add_le _ _).trans (add_le_add (B₁ τ hτ₁ f hf y hy i hi) (B₂ τ hτ₂ g hg y hy i hi))

/-- Rule 1, smooth coefficients with bounded derivatives on some strip. -/
public theorem bound_coeff_on (d : FlatCollar) (k : ℝ) (S : Set Signal) (hS : d.Bound k S)
    {ηb : ℝ} (hηb : ηb ∈ Ioc 0 d.ε)
    (b : Signal) (hb : ∀ y ∈ strip ηb, ContDiffAt ℝ ∞ b y)
    (hbB : ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ strip ηb, ‖iteratedFDeriv ℝ j b y‖ ≤ C) :
    d.Bound k ((fun f => b * f) '' S) := by
  obtain ⟨⟨η₀', hη₀', s₀'⟩, b₀⟩ := hS
  set η₀ := min η₀' ηb
  have hη₀ : η₀ ∈ Ioc 0 d.ε := min_mem_Ioc hη₀' hηb
  have s₀ : ∀ f ∈ S, ∀ y ∈ strip η₀, ContDiffAt ℝ ∞ f y :=
    fun f hf y hy => s₀' f hf y (strip_mono (min_le_left _ _) hy)
  choose Cb hCb using hbB
  refine ⟨⟨η₀, hη₀, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ y hy
    exact (hb y (strip_mono (min_le_right _ _) hy)).mul (s₀ f hf y hy)
  · intro j γ h0 h1 hk
    obtain ⟨C, hC, ε₁, hε₁, B₁⟩ := b₀ j γ h0 h1 hk
    set K : ℝ := ∑ l ∈ Finset.range (j + 1), |Cb l| with hKdef
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨2 ^ j * ((K + 1) * C), by positivity, min η₀ ε₁, min_mem_Ioc hη₀ hε₁, ?_⟩
    rintro τ hτ _ ⟨f, hf, rfl⟩ y hy i hi
    have hτ₀ := mem_Ioc_of_min_left hτ
    have hτ₁ := mem_Ioc_of_min_right hτ
    have hy₀ : y ∈ strip η₀ := strip_mono hτ₀.2 hy
    have hyε : y ∈ strip ηb := strip_mono (hτ₀.2.trans (min_le_right _ _)) hy
    have hFk : 0 ≤ C * d.F τ ^ (k - γ) :=
      (norm_nonneg _).trans (B₁ τ hτ₁ f hf y hy 0 (Nat.zero_le _))
    have hK : ∀ l ≤ i, ‖iteratedFDeriv ℝ l b y‖ ≤ K + 1 := by
      intro l hl
      refine (hCb l y hyε).trans ((le_abs_self _).trans ?_)
      have : |Cb l| ≤ K :=
        Finset.single_le_sum (f := fun l => |Cb l|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl.trans hi)))
      linarith
    refine (norm_iteratedFDeriv_mul_le_of_bounds i (hb y hyε) (s₀ f hf y hy₀) hK
      (fun l hl => B₁ τ hτ₁ f hf y hy l (hl.trans hi))).trans ?_
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hi
    have : 0 ≤ (K + 1) * (C * d.F τ ^ (k - γ)) := mul_nonneg (by linarith) hFk
    calc 2 ^ i * ((K + 1) * (C * d.F τ ^ (k - γ)))
        ≤ 2 ^ j * ((K + 1) * (C * d.F τ ^ (k - γ))) := mul_le_mul_of_nonneg_right h2 this
      _ = 2 ^ j * ((K + 1) * C) * d.F τ ^ (k - γ) := by ring

/-- Rule 1, smooth coefficients with bounded derivatives on the fixed strip. -/
public theorem bound_coeff (d : FlatCollar) (hε : 0 < d.ε) (k : ℝ) (S : Set Signal)
    (hS : d.Bound k S) (b : Signal) (hb : ∀ y ∈ strip d.ε, ContDiffAt ℝ ∞ b y)
    (hbB : ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ strip d.ε, ‖iteratedFDeriv ℝ j b y‖ ≤ C) :
    d.Bound k ((fun f => b * f) '' S) :=
  bound_coeff_on d k S hS ⟨hε, le_rfl⟩ b hb hbB

/-- Rule 1, a fixed directional derivative. -/
public theorem bound_diff (d : FlatCollar) (k : ℝ) (S : Set Signal) (hS : d.Bound k S)
    (w : ℝ × ℝ × ℝ) : d.Bound k ((fun f y => fderiv ℝ f y w) '' S) := by
  obtain ⟨⟨η₀, hη₀, s₀⟩, b₀⟩ := hS
  refine ⟨⟨η₀, hη₀, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ y hy
    exact contDiffAt_fderiv_apply w (s₀ f hf y hy)
  · intro j γ h0 h1 hk
    obtain ⟨C, hC, ε₁, hε₁, B₁⟩ := b₀ (j + 1) γ h0 h1 hk
    refine ⟨(‖w‖ + 1) * C, by positivity, min η₀ ε₁, min_mem_Ioc hη₀ hε₁, ?_⟩
    rintro τ hτ _ ⟨f, hf, rfl⟩ y hy i hi
    have hτ₀ := mem_Ioc_of_min_left hτ
    have hτ₁ := mem_Ioc_of_min_right hτ
    have hB := B₁ τ hτ₁ f hf y hy (i + 1) (Nat.succ_le_succ hi)
    have hFk : 0 ≤ C * d.F τ ^ (k - γ) := (norm_nonneg _).trans hB
    refine (norm_iteratedFDeriv_fderiv_apply_le i w (s₀ f hf y (strip_mono hτ₀.2 hy))).trans ?_
    calc ‖w‖ * ‖iteratedFDeriv ℝ (i + 1) f y‖ ≤ (‖w‖ + 1) * (C * d.F τ ^ (k - γ)) :=
          mul_le_mul (by linarith) hB (norm_nonneg _) (by positivity)
      _ = (‖w‖ + 1) * C * d.F τ ^ (k - γ) := by ring

/-! ### Rule 2 -/

/-- Rule 2, 𝔏 · 𝔏 ⊆ 𝔔. Needs only `0 ≤ F` on the short slabs. -/
public theorem bound_product (d : FlatCollar) (hF0 : ∀ τ ∈ Ioc 0 d.ε, 0 ≤ d.F τ)
    (S T : Set Signal) (hS : d.Bound 1 S) (hT : d.Bound 1 T) :
    d.Bound 2 (Set.image2 (· * ·) S T) := by
  obtain ⟨⟨η₁, hη₁, s₁⟩, b₁⟩ := hS
  obtain ⟨⟨η₂, hη₂, s₂⟩, b₂⟩ := hT
  refine ⟨⟨min η₁ η₂, min_mem_Ioc hη₁ hη₂, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩ y hy
    exact (s₁ f hf y (strip_mono (min_le_left _ _) hy)).mul
      (s₂ g hg y (strip_mono (min_le_right _ _) hy))
  · intro j γ h0 h1 _
    have g0 : 0 < γ / 2 := by linarith
    have g1 : γ / 2 < 1 := by linarith
    obtain ⟨C₁, hC₁, ε₁, hε₁, B₁⟩ := b₁ j (γ / 2) g0 g1 g1
    obtain ⟨C₂, hC₂, ε₂, hε₂, B₂⟩ := b₂ j (γ / 2) g0 g1 g1
    refine ⟨2 ^ j * (C₁ * C₂), by positivity, min (min η₁ η₂) (min ε₁ ε₂),
      min_mem_Ioc (min_mem_Ioc hη₁ hη₂) (min_mem_Ioc hε₁ hε₂), ?_⟩
    rintro τ hτ _ ⟨f, hf, g, hg, rfl⟩ y hy i hi
    have hτ₀ := mem_Ioc_of_min_left hτ
    have hτ₁ := mem_Ioc_of_min_left (mem_Ioc_of_min_right hτ)
    have hτ₂ := mem_Ioc_of_min_right (mem_Ioc_of_min_right hτ)
    have hy₁ : y ∈ strip η₁ := strip_mono (hτ₀.2.trans (min_le_left _ _)) hy
    have hy₂ : y ∈ strip η₂ := strip_mono (hτ₀.2.trans (min_le_right _ _)) hy
    have hF := hF0 τ ⟨hτ.1, hτ₀.2.trans ((min_le_left _ _).trans hη₁.2)⟩
    refine (norm_iteratedFDeriv_mul_le_of_bounds i (s₁ f hf y hy₁) (s₂ g hg y hy₂)
      (fun l hl => B₁ τ hτ₁ f hf y hy l (hl.trans hi))
      (fun l hl => B₂ τ hτ₂ g hg y hy l (hl.trans hi))).trans ?_
    have hsplit : d.F τ ^ ((2 : ℝ) - γ) = d.F τ ^ (1 - γ / 2) * d.F τ ^ (1 - γ / 2) := by
      rw [← Real.rpow_add' hF (by linarith)]; ring_nf
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hi
    rw [hsplit]
    have : 0 ≤ C₁ * d.F τ ^ (1 - γ / 2) * (C₂ * d.F τ ^ (1 - γ / 2)) := by positivity
    calc 2 ^ i * (C₁ * d.F τ ^ (1 - γ / 2) * (C₂ * d.F τ ^ (1 - γ / 2)))
        ≤ 2 ^ j * (C₁ * d.F τ ^ (1 - γ / 2) * (C₂ * d.F τ ^ (1 - γ / 2))) :=
          mul_le_mul_of_nonneg_right h2 this
      _ = 2 ^ j * (C₁ * C₂) * (d.F τ ^ (1 - γ / 2) * d.F τ ^ (1 - γ / 2)) := by ring

/-- Rule 2, 𝔔 ⊆ 𝔏. Needs `0 ≤ F ≤ 1` on short slabs. -/
public theorem bound_weaken (d : FlatCollar) (hF0 : ∀ τ ∈ Ioc 0 d.ε, 0 ≤ d.F τ)
    (hF1 : ∃ η ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 η, d.F τ ≤ 1)
    (S : Set Signal) (hS : d.Bound 2 S) : d.Bound 1 S := by
  obtain ⟨hs, b⟩ := hS
  obtain ⟨η₁, hη₁, F1⟩ := hF1
  refine ⟨hs, fun j γ h0 h1 _ => ?_⟩
  obtain ⟨C, hC, ε₁, hε₁, B⟩ := b j γ h0 h1 (by linarith)
  refine ⟨C, hC, min η₁ ε₁, min_mem_Ioc hη₁ hε₁, ?_⟩
  intro τ hτ f hf y hy i hi
  have hτ₁ := mem_Ioc_of_min_left hτ
  have hF := hF0 τ ⟨hτ.1, hτ₁.2.trans hη₁.2⟩
  refine (B τ (mem_Ioc_of_min_right hτ) f hf y hy i hi).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' hF (F1 τ hτ₁) (by linarith) (by linarith)) hC.le

/-! ### Rules 1 and 5 for modes -/

theorem modeStrip_mono {a b : ℝ} (h : a ≤ b) {y : ℝ × ℝ} (hy : y.1 ∈ Icc 0 a) : y.1 ∈ Icc 0 b :=
  ⟨hy.1, hy.2.trans h⟩

/-- Rule 1, sums of modes. -/
public theorem modeBound_add (d : FlatCollar) (k : ℝ) (S T : Set Modes)
    (hS : d.ModeBound k S) (hT : d.ModeBound k T) :
    d.ModeBound k (Set.image2 (· + ·) S T) := by
  obtain ⟨⟨η₁, hη₁, s₁⟩, b₁⟩ := hS
  obtain ⟨⟨η₂, hη₂, s₂⟩, b₂⟩ := hT
  refine ⟨⟨min η₁ η₂, min_mem_Ioc hη₁ hη₂, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩ n hn y hy
    exact (s₁ f hf n hn y (modeStrip_mono (min_le_left _ _) hy)).add
      (s₂ g hg n hn y (modeStrip_mono (min_le_right _ _) hy))
  · intro a j γ h0 h1 hk
    obtain ⟨C₁, hC₁, ε₁, hε₁, B₁⟩ := b₁ a j γ h0 h1 hk
    obtain ⟨C₂, hC₂, ε₂, hε₂, B₂⟩ := b₂ a j γ h0 h1 hk
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, min (min η₁ η₂) (min ε₁ ε₂),
      min_mem_Ioc (min_mem_Ioc hη₁ hη₂) (min_mem_Ioc hε₁ hε₂), ?_⟩
    rintro τ hτ _ ⟨f, hf, g, hg, rfl⟩ n hn y hy i hi
    have hτ₀ := mem_Ioc_of_min_left hτ
    have hτ₁ := mem_Ioc_of_min_left (mem_Ioc_of_min_right hτ)
    have hτ₂ := mem_Ioc_of_min_right (mem_Ioc_of_min_right hτ)
    have hy₁ : y.1 ∈ Icc 0 η₁ := modeStrip_mono (hτ₀.2.trans (min_le_left _ _)) hy
    have hy₂ : y.1 ∈ Icc 0 η₂ := modeStrip_mono (hτ₀.2.trans (min_le_right _ _)) hy
    change |(n : ℝ)| ^ a * ‖iteratedFDeriv ℝ i (f n + g n) y‖ ≤ _
    rw [iteratedFDeriv_add_apply (contDiffAt_infty.mp (s₁ f hf n hn y hy₁) i)
      (contDiffAt_infty.mp (s₂ g hg n hn y hy₂) i), add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (B₁ τ hτ₁ f hf n hn y hy i hi) (B₂ τ hτ₂ g hg n hn y hy i hi)

/-- Rule 1, coefficients of `(r, m)` independent of the mode. -/
public theorem modeBound_coeff (d : FlatCollar) (k : ℝ) (S : Set Modes) (hS : d.ModeBound k S)
    (b : ℝ × ℝ → ℂ) (hb : ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 d.ε → ContDiffAt ℝ ∞ b y)
    (hbB : ∀ j : ℕ, ∃ C : ℝ, ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 d.ε → ‖iteratedFDeriv ℝ j b y‖ ≤ C) :
    d.ModeBound k ((fun f n => b * f n) '' S) := by
  obtain ⟨⟨η₀, hη₀, s₀⟩, b₀⟩ := hS
  choose Cb hCb using hbB
  refine ⟨⟨η₀, hη₀, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ n hn y hy
    exact (hb y (modeStrip_mono hη₀.2 hy)).mul (s₀ f hf n hn y hy)
  · intro a j γ h0 h1 hk
    obtain ⟨C, hC, ε₁, hε₁, B₁⟩ := b₀ a j γ h0 h1 hk
    set K : ℝ := ∑ l ∈ Finset.range (j + 1), |Cb l| with hKdef
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨2 ^ j * ((K + 1) * C), by positivity, min η₀ ε₁, min_mem_Ioc hη₀ hε₁, ?_⟩
    rintro τ hτ _ ⟨f, hf, rfl⟩ n hn y hy i hi
    have hτ₀ := mem_Ioc_of_min_left hτ
    have hτ₁ := mem_Ioc_of_min_right hτ
    have hy₀ : y.1 ∈ Icc 0 η₀ := modeStrip_mono hτ₀.2 hy
    have hyε : y.1 ∈ Icc 0 d.ε := modeStrip_mono (hτ₀.2.trans hη₀.2) hy
    have hn1 : 0 < |(n : ℝ)| ^ a := pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) a
    have hFk : 0 ≤ C * d.F τ ^ (k - γ) :=
      (mul_nonneg hn1.le (norm_nonneg _)).trans (B₁ τ hτ₁ f hf n hn y hy 0 (Nat.zero_le _))
    have hK : ∀ l ≤ i, ‖iteratedFDeriv ℝ l b y‖ ≤ K + 1 := by
      intro l hl
      refine (hCb l y hyε).trans ((le_abs_self _).trans ?_)
      have : |Cb l| ≤ K :=
        Finset.single_le_sum (f := fun l => |Cb l|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl.trans hi)))
      linarith
    have hA : ∀ l ≤ i, ‖iteratedFDeriv ℝ l (f n) y‖ ≤ (|(n : ℝ)| ^ a)⁻¹ * (C * d.F τ ^ (k - γ)) := by
      intro l hl
      rw [← div_eq_inv_mul, le_div_iff₀ hn1, mul_comm]
      exact B₁ τ hτ₁ f hf n hn y hy l (hl.trans hi)
    have main := norm_iteratedFDeriv_mul_le_of_bounds i (hb y hyε) (s₀ f hf n hn y hy₀) hK hA
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hi
    have e : (|(n : ℝ)| ^ a) * (2 ^ i * ((K + 1) * ((|(n : ℝ)| ^ a)⁻¹ * (C * d.F τ ^ (k - γ))))) =
        2 ^ i * ((K + 1) * (C * d.F τ ^ (k - γ))) := by
      field_simp
    have : 0 ≤ (K + 1) * (C * d.F τ ^ (k - γ)) := mul_nonneg (by linarith) hFk
    calc |(n : ℝ)| ^ a * ‖iteratedFDeriv ℝ i (b * f n) y‖
        ≤ |(n : ℝ)| ^ a * (2 ^ i * ((K + 1) * ((|(n : ℝ)| ^ a)⁻¹ * (C * d.F τ ^ (k - γ))))) :=
          mul_le_mul_of_nonneg_left main hn1.le
      _ = 2 ^ i * ((K + 1) * (C * d.F τ ^ (k - γ))) := e
      _ ≤ 2 ^ j * ((K + 1) * (C * d.F τ ^ (k - γ))) := mul_le_mul_of_nonneg_right h2 this
      _ = 2 ^ j * ((K + 1) * C) * d.F τ ^ (k - γ) := by ring

/-- Rule 1, a fixed directional derivative in `(r, m)`. -/
public theorem modeBound_diff (d : FlatCollar) (k : ℝ) (S : Set Modes) (hS : d.ModeBound k S)
    (w : ℝ × ℝ) : d.ModeBound k ((fun f n y => fderiv ℝ (f n) y w) '' S) := by
  obtain ⟨⟨η₀, hη₀, s₀⟩, b₀⟩ := hS
  refine ⟨⟨η₀, hη₀, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ n hn y hy
    exact contDiffAt_fderiv_apply w (s₀ f hf n hn y hy)
  · intro a j γ h0 h1 hk
    obtain ⟨C, hC, ε₁, hε₁, B₁⟩ := b₀ a (j + 1) γ h0 h1 hk
    refine ⟨(‖w‖ + 1) * C, by positivity, min η₀ ε₁, min_mem_Ioc hη₀ hε₁, ?_⟩
    rintro τ hτ _ ⟨f, hf, rfl⟩ n hn y hy i hi
    have hτ₀ := mem_Ioc_of_min_left hτ
    have hτ₁ := mem_Ioc_of_min_right hτ
    have hB := B₁ τ hτ₁ f hf n hn y hy (i + 1) (Nat.succ_le_succ hi)
    have hn1 : 0 ≤ |(n : ℝ)| ^ a := by positivity
    have hFk : 0 ≤ C * d.F τ ^ (k - γ) := (mul_nonneg hn1 (norm_nonneg _)).trans hB
    have hD := norm_iteratedFDeriv_fderiv_apply_le i w (s₀ f hf n hn y (modeStrip_mono hτ₀.2 hy))
    calc |(n : ℝ)| ^ a * ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ (f n) y w) y‖
        ≤ |(n : ℝ)| ^ a * (‖w‖ * ‖iteratedFDeriv ℝ (i + 1) (f n) y‖) :=
          mul_le_mul_of_nonneg_left hD hn1
      _ = ‖w‖ * (|(n : ℝ)| ^ a * ‖iteratedFDeriv ℝ (i + 1) (f n) y‖) := by ring
      _ ≤ (‖w‖ + 1) * (C * d.F τ ^ (k - γ)) :=
          mul_le_mul (by linarith) hB (by positivity) (by positivity)
      _ = (‖w‖ + 1) * C * d.F τ ^ (k - γ) := by ring

/-- Rule 5, a fixed real power of the frequency. -/
public theorem modeBound_polynomial (d : FlatCollar) (k : ℝ) (S : Set Modes)
    (hS : d.ModeBound k S) (a : ℝ) :
    d.ModeBound k ((fun f n y => |(n : ℝ)| ^ a • f n y) '' S) := by
  obtain ⟨⟨η₀, hη₀, s₀⟩, b₀⟩ := hS
  refine ⟨⟨η₀, hη₀, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ n hn y hy
    exact (s₀ f hf n hn y hy).const_smul _
  · intro b j γ h0 h1 hk
    obtain ⟨C, hC, ε₁, hε₁, B₁⟩ := b₀ (b + ⌈a⌉₊) j γ h0 h1 hk
    refine ⟨C, hC, min η₀ ε₁, min_mem_Ioc hη₀ hε₁, ?_⟩
    rintro τ hτ _ ⟨f, hf, rfl⟩ n hn y hy i hi
    have hτ₀ := mem_Ioc_of_min_left hτ
    have hτ₁ := mem_Ioc_of_min_right hτ
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    have hpow : |(n : ℝ)| ^ a ≤ |(n : ℝ)| ^ ⌈a⌉₊ := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil a)
    have hpos : 0 ≤ |(n : ℝ)| ^ a := Real.rpow_nonneg (abs_nonneg _) a
    have hs := contDiffAt_infty.mp (s₀ f hf n hn y (modeStrip_mono hτ₀.2 hy)) i
    rw [iteratedFDeriv_const_smul_apply' hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
    refine le_trans ?_ (B₁ τ hτ₁ f hf n hn y hy i hi)
    rw [pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (by positivity)

end QS.FlatCollar
