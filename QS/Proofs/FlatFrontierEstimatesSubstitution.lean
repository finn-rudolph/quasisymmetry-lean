module

public import QS.Statements.FlatFrontierEstimates
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Smooth substitution (closure rule 3). The expression `Ξ(y, f(y))` with `Ξ(y, 0) = 0` and
small inputs `f ∈ 𝔏` stays in `𝔏`, and in `𝔔` if `∂_u Ξ(y, 0) = 0`. The order-zero sizes are
`|Ξ(y, f)| ≤ C |f|` and `≤ C |f|²` (mean values in `u`); the derivatives are bounded uniformly
by Faà di Bruno; the interpolation estimate for uniform families (`bound_of_family`) gives all
derivatives. The proof uses the rapid decay of `F` on a valid collar. -/

namespace QS.FlatCollar

open Set Filter Topology
open scoped ContDiff Nat

/-- Faà di Bruno at one point, for an outer map smooth at the image point only. -/
public theorem norm_iteratedFDeriv_comp_le_at' {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : F → G} {f : E → F} {x : E}
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) {C D : ℝ}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n ! * C * D ^ n := by
  obtain ⟨v, hv, hgv⟩ := (contDiffAt_infty.mp hg n).contDiffOn le_rfl (by simp)
  obtain ⟨U, hUv, hUo, hxU⟩ := mem_nhds_iff.mp hv
  obtain ⟨u, hu, hfu⟩ := (contDiffAt_infty.mp hf n).contDiffOn le_rfl (by simp)
  obtain ⟨t, htu, hto, hxt⟩ := mem_nhds_iff.mp hu
  have hft : ContDiffOn ℝ n f t := hfu.mono htu
  set s := t ∩ f ⁻¹' U
  have hso : IsOpen s := hft.continuousOn.isOpen_inter_preimage hto hUo
  have hxs : x ∈ s := ⟨hxt, hxU⟩
  have hgn : ContDiffOn ℝ n g U := hgv.mono hUv
  have key := norm_iteratedFDerivWithin_comp_le hgn (hft.mono inter_subset_left) le_rfl
    hUo.uniqueDiffOn hso.uniqueDiffOn (fun z hz => hz.2) hxs (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hUo hxU]; exact hC i hi)
    (fun i h1 hi => by rw [iteratedFDerivWithin_of_isOpen i hso hxs]; exact hD i h1 hi)
  rwa [iteratedFDerivWithin_of_isOpen n hso hxs] at key

/-- Uniform constants for finitely many indices. -/
public theorem fin_uniform {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε) (P : ι → ℝ → ℝ → Prop)
    (hmono : ∀ a C C' η η', C ≤ C' → 0 < η' → η' ≤ η → η ≤ ε → P a C η → P a C' η')
    (h : ∀ a, ∃ C > 0, ∃ η ∈ Ioc 0 ε, P a C η) : ∃ C > 0, ∃ η ∈ Ioc 0 ε, ∀ a, P a C η := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, ε, ⟨hε, le_rfl⟩, fun a => isEmptyElim a⟩
  choose C hC η hη hP using h
  have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty η :=
    (Finset.lt_inf'_iff _).2 fun a _ => (hη a).1
  refine ⟨∑ a, C a, Finset.sum_pos (fun a _ => hC a) Finset.univ_nonempty,
    Finset.univ.inf' Finset.univ_nonempty η, ⟨hpos,
      (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary ι))).trans (hη _).2⟩, fun a => ?_⟩
  exact hmono a _ _ _ _ (Finset.single_le_sum (fun b _ => (hC b).le) (Finset.mem_univ a))
    hpos (Finset.inf'_le _ (Finset.mem_univ a)) (hη a).2 (hP a)

/-- A derivative of a vector of real signals, bounded by those of its complex components. -/
theorem norm_iteratedFDeriv_pi_le {q l : ℕ} {f : ℝ × ℝ × ℝ → Fin q → ℝ} {y : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ ∞ f y) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : Fin q, ‖iteratedFDeriv ℝ l (fun y => (f y i : ℂ)) y‖ ≤ M) :
    ‖iteratedFDeriv ℝ l f y‖ ≤ M := by
  refine ContinuousMultilinearMap.opNorm_le_bound hM fun m => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  set L : (Fin q → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : (Fin q → ℝ) →L[ℝ] ℝ)
    with hL
  have hfun : (fun y => (f y i : ℂ)) = L ∘ f := by
    funext z; simp [hL]
  have hc : iteratedFDeriv ℝ l (fun y => (f y i : ℂ)) y =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ l f y) := by
    rw [hfun]; exact L.iteratedFDeriv_comp_left hf (by simp)
  have h1 := (iteratedFDeriv ℝ l (fun y => (f y i : ℂ)) y).le_opNorm m
  rw [hc] at h1
  have h2 : ‖(L.compContinuousMultilinearMap (iteratedFDeriv ℝ l f y)) m‖ =
      ‖iteratedFDeriv ℝ l f y m i‖ := by
    simp [hL]
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h3 := h i
  rw [hc] at h3
  exact h3

public theorem norm_iteratedFDeriv_id_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : ℕ}
    (hl : 1 ≤ l) (x : E) : ‖iteratedFDeriv ℝ l (id : E → E) x‖ ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  have hfid : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ _ :=
    funext fun _ => fderiv_id
  rw [← norm_iteratedFDeriv_fderiv, hfid]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply, norm_zero]; exact zero_le_one

/-- The derivatives of `u ↦ (y, u)`. -/
theorem norm_iteratedFDeriv_slice_le {q l : ℕ} (y : ℝ × ℝ × ℝ) (w : Fin q → ℝ) (hl : 1 ≤ l) :
    ‖iteratedFDeriv ℝ l (fun u : Fin q → ℝ => (y, u)) w‖ ≤ 1 := by
  have hp : iteratedFDeriv ℝ l (fun u : Fin q → ℝ => (y, u)) w =
      (iteratedFDeriv ℝ l (fun _ : Fin q → ℝ => y) w).prod (iteratedFDeriv ℝ l id w) :=
    iteratedFDeriv_prodMk contDiffAt_const
      (contDiffAt_id : ContDiffAt ℝ ∞ (id : (Fin q → ℝ) → (Fin q → ℝ)) w) (by simp)
  rw [hp, ContinuousMultilinearMap.opNorm_prod]
  refine max_le ?_ (norm_iteratedFDeriv_id_le hl w)
  rw [iteratedFDeriv_const_of_ne (by omega : l ≠ 0), Pi.zero_apply, norm_zero]
  exact zero_le_one

/-- The derivatives of `y ↦ (y, f y)`. -/
theorem norm_iteratedFDeriv_graph_le {q l : ℕ} {f : ℝ × ℝ × ℝ → Fin q → ℝ} {y : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ ∞ f y) {M : ℝ} (hM : 0 ≤ M) (hl : 1 ≤ l)
    (h : ‖iteratedFDeriv ℝ l f y‖ ≤ M) :
    ‖iteratedFDeriv ℝ l (fun z => (z, f z)) y‖ ≤ (1 + M) ^ l := by
  have hp := iteratedFDeriv_prodMk (𝕜 := ℝ) (x := y) (contDiffAt_id (𝕜 := ℝ)) hf
    (i := l) (by simp)
  have e : (fun x : ℝ × ℝ × ℝ => (id x, f x)) = fun z => (z, f z) := rfl
  rw [e] at hp
  rw [hp, ContinuousMultilinearMap.opNorm_prod]
  have h1 : 1 + M ≤ (1 + M) ^ l := le_self_pow₀ (by linarith) (by omega)
  have hid : ‖iteratedFDeriv ℝ l (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) y‖ ≤ 1 :=
    norm_iteratedFDeriv_id_le hl y
  exact max_le (hid.trans (by linarith)) (h.trans (by linarith))

/-! ### Rule 3, first half -/

/-- Rule 3: the substitution stays in `𝔏`, and in `𝔔` if also `∂_u Ξ(y, 0) = 0`. -/
theorem smoothSubstitution_parts (d : FlatCollar) (hd : d.Valid) (q : ℕ)
    (S : Set (ℝ × ℝ × ℝ → Fin q → ℝ))
    (hS : ∀ i : Fin q, d.Bound 1 ((fun f y => (f y i : ℂ)) '' S))
    (Ξ : (ℝ × ℝ × ℝ) × (Fin q → ℝ) → ℂ)
    (hΞ : ∃ δ : ℝ, 0 < δ ∧
      (∀ y ∈ strip d.ε, ∀ u, ‖u‖ ≤ δ → ContDiffAt ℝ ∞ Ξ (y, u)) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ strip d.ε, ∀ u, ‖u‖ ≤ δ →
        ‖iteratedFDeriv ℝ j Ξ (y, u)‖ ≤ C)
    (hΞ0 : ∀ y ∈ strip d.ε, Ξ (y, 0) = 0) :
    d.Bound 1 ((fun f y => Ξ (y, f y)) '' S) ∧
      ((∀ y ∈ strip d.ε, fderiv ℝ (fun u => Ξ (y, u)) 0 = 0) →
        d.Bound 2 ((fun f y => Ξ (y, f y)) '' S)) := by
  obtain ⟨δ, hδ, hΞs, hΞb⟩ := hΞ
  have hε := hd.width
  have hF0 := F_nonneg_of_valid d hd
  -- uniform smoothness of the inputs
  obtain ⟨-, -, η₀, hη₀, hsm⟩ := fin_uniform (ι := Fin q) hε
    (fun i _ η => ∀ f ∈ S, ∀ y ∈ strip η, ContDiffAt ℝ ∞ (fun y => (f y i : ℂ)) y)
    (fun i C C' η η' _ _ hη _ h f hf y hy => h f hf y (strip_mono' hη hy))
    (fun i => by
      obtain ⟨η, hη, h⟩ := (hS i).1
      exact ⟨1, one_pos, η, hη, fun f hf y hy => h _ ⟨f, hf, rfl⟩ y hy⟩)
  have hfs : ∀ f ∈ S, ∀ y ∈ strip η₀, ContDiffAt ℝ ∞ f y := by
    intro f hf y hy
    refine contDiffAt_pi.2 fun i => ?_
    have h1 := (Complex.reCLM.contDiff.contDiffAt).comp y (hsm i f hf y hy)
    have e : (Complex.reCLM ∘ fun y => (f y i : ℂ)) = fun y => f y i := by
      funext z; simp
    rwa [e] at h1
  -- uniform derivative bounds of the inputs
  have hcomp : ∀ (j : ℕ) (γ : ℝ), 0 < γ → γ < 1 → ∃ C > 0, ∃ η ∈ Ioc 0 d.ε,
      ∀ τ ∈ Ioc 0 η, ∀ f ∈ S, ∀ y ∈ strip τ, ∀ l ≤ j, ∀ i : Fin q,
        ‖iteratedFDeriv ℝ l (fun y => (f y i : ℂ)) y‖ ≤ C * d.F τ ^ (1 - γ) := by
    intro j γ hγ0 hγ1
    obtain ⟨C, hC, η, hη, h⟩ := fin_uniform (ι := Fin q) hε
      (fun i C η => ∀ τ ∈ Ioc 0 η, ∀ f ∈ S, ∀ y ∈ strip τ, ∀ l ≤ j,
        ‖iteratedFDeriv ℝ l (fun y => (f y i : ℂ)) y‖ ≤ C * d.F τ ^ (1 - γ))
      (fun i C C' η η' hCC _ hηη hηε h τ hτ f hf y hy l hl =>
        (h τ ⟨hτ.1, hτ.2.trans hηη⟩ f hf y hy l hl).trans (mul_le_mul_of_nonneg_right hCC
          (Real.rpow_nonneg (hF0 τ ⟨hτ.1, (hτ.2.trans hηη).trans hηε⟩) _)))
      (fun i => by
        obtain ⟨C, hC, η, hη, h⟩ := (hS i).2 j γ hγ0 hγ1 hγ1
        exact ⟨C, hC, η, hη, fun τ hτ f hf y hy l hl => h τ hτ _ ⟨f, hf, rfl⟩ y hy l hl⟩)
    exact ⟨C, hC, η, hη, fun τ hτ f hf y hy l hl i => h i τ hτ f hf y hy l hl⟩
  -- the strip of smoothness: inputs below δ
  obtain ⟨Cs, hCs, ηs, hηs, Hs⟩ := hcomp 0 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Cf, hCf, hFf⟩ := departure_flat_of_valid d hd 1
  set c := min 1 ((δ / Cs) ^ (2 : ℝ)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  set ε' := min (min η₀ ηs) (c / Cf) with hε'
  have hε'0 : 0 < ε' := lt_min (lt_min hη₀.1 hηs.1) (by positivity)
  have hε'η₀ : ε' ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε'ηs : ε' ≤ ηs := (min_le_left _ _).trans (min_le_right _ _)
  have hε'ε : ε' ≤ d.ε := hε'η₀.trans hη₀.2
  have hFc : ∀ τ ∈ Ioc 0 ε', d.F τ ≤ c := by
    intro τ hτ
    have h1 := hFf τ ⟨hτ.1, hτ.2.trans hε'ε⟩
    rw [pow_one] at h1
    calc d.F τ ≤ Cf * τ := h1
      _ ≤ Cf * (c / Cf) := mul_le_mul_of_nonneg_left (hτ.2.trans (min_le_right _ _)) hCf.le
      _ = c := by field_simp
  have hsmall : ∀ f ∈ S, ∀ y ∈ strip ε', ‖f y‖ ≤ δ := by
    intro f hf y hy
    have hF := hF0 ε' ⟨hε'0, hε'ε⟩
    have hfy := hfs f hf y (strip_mono' hε'η₀ hy)
    have h1 := norm_iteratedFDeriv_pi_le (l := 0) hfy
      (mul_nonneg hCs.le (Real.rpow_nonneg hF _))
      fun i => Hs ε' ⟨hε'0, hε'ηs⟩ f hf y hy 0 le_rfl i
    rw [norm_iteratedFDeriv_zero] at h1
    have h2 : d.F ε' ^ (1 - 1 / 2 : ℝ) ≤ δ / Cs := by
      have hb : d.F ε' ^ (1 - 1 / 2 : ℝ) ≤ ((δ / Cs) ^ (2 : ℝ)) ^ (1 - 1 / 2 : ℝ) :=
        Real.rpow_le_rpow hF ((hFc ε' ⟨hε'0, le_rfl⟩).trans (min_le_right _ _)) (by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num,
        Real.rpow_one] at hb
    calc ‖f y‖ ≤ Cs * d.F ε' ^ (1 - 1 / 2 : ℝ) := h1
      _ ≤ Cs * (δ / Cs) := mul_le_mul_of_nonneg_left h2 hCs.le
      _ = δ := by field_simp
  have hstrip : ∀ y ∈ strip ε', y ∈ strip d.ε := fun y hy => strip_mono' hε'ε hy
  have hgraph : ∀ f ∈ S, ∀ y ∈ strip ε', ContDiffAt ℝ ∞ (fun z => (z, f z)) y :=
    fun f hf y hy => contDiffAt_id.prodMk (hfs f hf y (strip_mono' hε'η₀ hy))
  -- smoothness
  have hHs : ∀ h ∈ (fun f y => Ξ (y, f y)) '' S, ∀ y ∈ strip ε', ContDiffAt ℝ ∞ h y := by
    rintro _ ⟨f, hf, rfl⟩ y hy
    exact (hΞs y (hstrip y hy) (f y) (hsmall f hf y hy)).comp y (hgraph f hf y hy)
  -- uniformly bounded derivatives (Faà di Bruno)
  choose CΞ hCΞ using hΞb
  have hHb : ∀ j : ℕ, ∃ C : ℝ, ∃ η > 0, ∀ τ ∈ Ioc 0 η, ∀ h ∈ (fun f y => Ξ (y, f y)) '' S,
      ∀ y ∈ strip τ, ‖iteratedFDeriv ℝ j h y‖ ≤ C := by
    intro j
    set A := ∑ l ∈ Finset.range (j + 1), |CΞ l| with hA
    obtain ⟨Cj, hCj, ηj, hηj, Hj⟩ := hcomp j (1 / 2) (by norm_num) (by norm_num)
    refine ⟨j ! * A * (1 + Cj) ^ j, min ηj ε', lt_min hηj.1 hε'0, ?_⟩
    rintro τ hτ _ ⟨f, hf, rfl⟩ y hy
    have hτj : τ ∈ Ioc 0 ηj := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
    have hτ' : τ ≤ ε' := hτ.2.trans (min_le_right _ _)
    have hy' : y ∈ strip ε' := strip_mono' hτ' hy
    have hFτ := hF0 τ ⟨hτ.1, hτ'.trans hε'ε⟩
    have hF12 : d.F τ ^ (1 - 1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one hFτ ((hFc τ ⟨hτ.1, hτ'⟩).trans (min_le_left _ _)) (by norm_num)
    have hfy := hfs f hf y (strip_mono' hε'η₀ hy')
    have hDf : ∀ l ≤ j, ‖iteratedFDeriv ℝ l f y‖ ≤ Cj := fun l hl =>
      norm_iteratedFDeriv_pi_le hfy hCj.le fun i =>
        (Hj τ hτj f hf y hy l hl i).trans (mul_le_of_le_one_right hCj.le hF12)
    have key := norm_iteratedFDeriv_comp_le_at' (g := Ξ) (f := fun z => (z, f z)) (x := y)
      (hΞs y (hstrip y hy') (f y) (hsmall f hf y hy')) (hgraph f hf y hy') j (C := A)
      (D := 1 + Cj)
      (fun l hl => (hCΞ l y (hstrip y hy') (f y) (hsmall f hf y hy')).trans
        ((le_abs_self _).trans (Finset.single_le_sum (f := fun l => |CΞ l|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))))
      (fun l h1 hl => norm_iteratedFDeriv_graph_le hfy hCj.le h1 (hDf l hl))
    exact key
  -- order zero: `|Ξ(y, f)| ≤ C |f|`
  have hH0 : ∀ b : ℝ, 0 < b → b < 1 → ∃ C : ℝ, ∃ η > 0, ∀ τ ∈ Ioc 0 η,
      ∀ h ∈ (fun f y => Ξ (y, f y)) '' S, ∀ y ∈ strip τ, ‖h y‖ ≤ C * d.F τ ^ b := by
    intro b hb0 hb1
    obtain ⟨Cb, hCb, ηb, hηb, Hb⟩ := hcomp 0 (1 - b) (by linarith) (by linarith)
    refine ⟨|CΞ 1| * Cb, min ηb ε', lt_min hηb.1 hε'0, ?_⟩
    rintro τ hτ _ ⟨f, hf, rfl⟩ y hy
    have hτb : τ ∈ Ioc 0 ηb := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
    have hτ' : τ ≤ ε' := hτ.2.trans (min_le_right _ _)
    have hy' : y ∈ strip ε' := strip_mono' hτ' hy
    have hyε : y ∈ strip d.ε := hstrip y hy'
    have hFτ := hF0 τ ⟨hτ.1, hτ'.trans hε'ε⟩
    have hfy := hfs f hf y (strip_mono' hε'η₀ hy')
    have hsz : ‖f y‖ ≤ Cb * d.F τ ^ b := by
      have h1 := norm_iteratedFDeriv_pi_le (l := 0) hfy
        (mul_nonneg hCb.le (Real.rpow_nonneg hFτ _)) fun i => Hb τ hτb f hf y hy 0 le_rfl i
      rw [norm_iteratedFDeriv_zero, show (1 : ℝ) - (1 - b) = b by ring] at h1
      exact h1
    set r := ‖f y‖ with hr
    have hrδ : r ≤ δ := hsmall f hf y hy'
    have hconv : Convex ℝ ({y} ×ˢ Metric.closedBall (0 : Fin q → ℝ) r) :=
      (convex_singleton y).prod (convex_closedBall 0 r)
    have hmem : ∀ p ∈ {y} ×ˢ Metric.closedBall (0 : Fin q → ℝ) r, p = (y, p.2) ∧ ‖p.2‖ ≤ δ := by
      rintro ⟨y', u⟩ ⟨hy'', hu⟩
      have e : y' = y := hy''
      refine ⟨by rw [e], ?_⟩
      have : ‖u‖ ≤ r := mem_closedBall_zero_iff.mp hu
      exact this.trans hrδ
    have hdiff : ∀ p ∈ {y} ×ˢ Metric.closedBall (0 : Fin q → ℝ) r, DifferentiableAt ℝ Ξ p := by
      intro p hp
      obtain ⟨e, hu⟩ := hmem p hp
      rw [e]
      exact (hΞs y hyε p.2 hu).differentiableAt (by simp)
    have hbd : ∀ p ∈ {y} ×ˢ Metric.closedBall (0 : Fin q → ℝ) r, ‖fderiv ℝ Ξ p‖ ≤ |CΞ 1| := by
      intro p hp
      obtain ⟨e, hu⟩ := hmem p hp
      rw [e, ← norm_iteratedFDeriv_one]
      exact (hCΞ 1 y hyε p.2 hu).trans (le_abs_self _)
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbd
      (x := (y, 0)) (y := (y, f y)) ⟨mem_singleton y, Metric.mem_closedBall_self (norm_nonneg _)⟩
      ⟨mem_singleton y, mem_closedBall_zero_iff.mpr le_rfl⟩
    rw [hΞ0 y hyε, sub_zero] at hmv
    have hnorm : ‖((y, f y) : (ℝ × ℝ × ℝ) × (Fin q → ℝ)) - (y, 0)‖ = ‖f y‖ := by
      rw [Prod.mk_sub_mk, sub_self, sub_zero]
      simp [Prod.norm_def]
    calc ‖Ξ (y, f y)‖ ≤ |CΞ 1| * ‖((y, f y) : (ℝ × ℝ × ℝ) × (Fin q → ℝ)) - (y, 0)‖ := hmv
      _ = |CΞ 1| * ‖f y‖ := by rw [hnorm]
      _ ≤ |CΞ 1| * (Cb * d.F τ ^ b) := mul_le_mul_of_nonneg_left hsz (abs_nonneg _)
      _ = |CΞ 1| * Cb * d.F τ ^ b := by ring
  refine ⟨bound_of_family d hd _ hε'0 hε'ε hHs hHb hH0, fun hD => ?_⟩
  -- order zero, second order: `|Ξ(y, f)| ≤ C |f|²`
  obtain ⟨C₂, hC₂def⟩ : ∃ C : ℝ, C = 2 * (|CΞ 0| + |CΞ 1| + |CΞ 2|) := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂def]; positivity
  refine bound_of_family d hd _ hε'0 hε'ε hHs hHb ?_
  intro b hb0 hb2
  obtain ⟨Cb, hCb, ηb, hηb, Hb⟩ := hcomp 0 (1 - b / 2) (by linarith) (by linarith)
  refine ⟨C₂ * Cb ^ 2, min ηb ε', lt_min hηb.1 hε'0, ?_⟩
  rintro τ hτ _ ⟨f, hf, rfl⟩ y hy
  have hτb : τ ∈ Ioc 0 ηb := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hτ' : τ ≤ ε' := hτ.2.trans (min_le_right _ _)
  have hy' : y ∈ strip ε' := strip_mono' hτ' hy
  have hyε : y ∈ strip d.ε := hstrip y hy'
  have hFτ := hF0 τ ⟨hτ.1, hτ'.trans hε'ε⟩
  have hfy := hfs f hf y (strip_mono' hε'η₀ hy')
  have hsz : ‖f y‖ ≤ Cb * d.F τ ^ (b / 2) := by
    have h1 := norm_iteratedFDeriv_pi_le (l := 0) hfy
      (mul_nonneg hCb.le (Real.rpow_nonneg hFτ _)) fun i => Hb τ hτb f hf y hy 0 le_rfl i
    rw [norm_iteratedFDeriv_zero, show (1 : ℝ) - (1 - b / 2) = b / 2 by ring] at h1
    exact h1
  set ζ : (Fin q → ℝ) → ℂ := fun u => Ξ (y, u) with hζ
  have hζs : ∀ w : Fin q → ℝ, ‖w‖ ≤ δ → ContDiffAt ℝ ∞ ζ w := fun w hw =>
    (hΞs y hyε w hw).comp w (contDiffAt_const.prodMk contDiffAt_id)
  have hζ2 : ∀ w : Fin q → ℝ, ‖w‖ ≤ δ → ‖iteratedFDeriv ℝ 2 ζ w‖ ≤ C₂ := by
    intro w hw
    have key := norm_iteratedFDeriv_comp_le_at' (g := Ξ) (f := fun u : Fin q → ℝ => (y, u))
      (x := w) (hΞs y hyε w hw) (contDiffAt_const.prodMk contDiffAt_id) 2
      (C := |CΞ 0| + |CΞ 1| + |CΞ 2|) (D := 1)
      (fun i hi => by
        have hb := hCΞ i y hyε w hw
        interval_cases i
        · linarith [le_abs_self (CΞ 0), abs_nonneg (CΞ 1), abs_nonneg (CΞ 2)]
        · linarith [le_abs_self (CΞ 1), abs_nonneg (CΞ 0), abs_nonneg (CΞ 2)]
        · linarith [le_abs_self (CΞ 2), abs_nonneg (CΞ 0), abs_nonneg (CΞ 1)])
      (fun i h1 _ => by rw [one_pow]; exact norm_iteratedFDeriv_slice_le y w h1)
    refine key.trans (le_of_eq ?_)
    rw [hC₂def]; norm_num [Nat.factorial]
  have step1 : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) δ, ‖fderiv ℝ ζ w‖ ≤ C₂ * ‖w‖ := by
    intro w hw
    have hmv := (convex_closedBall (0 : Fin q → ℝ) δ).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ ζ) (C := C₂)
      (fun v hv => ((hζs v (mem_closedBall_zero_iff.mp hv)).fderiv_right (m := 1)
        (by simp)).differentiableAt (by simp))
      (fun v hv => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hζ2 v (mem_closedBall_zero_iff.mp hv))
      (Metric.mem_closedBall_self hδ.le) hw
    rwa [hD y hyε, sub_zero, sub_zero] at hmv
  set r := ‖f y‖ with hr
  have hrδ : r ≤ δ := hsmall f hf y hy'
  have step2 := (convex_closedBall (0 : Fin q → ℝ) r).norm_image_sub_le_of_norm_fderiv_le
    (f := ζ) (C := C₂ * r)
    (fun v hv => (hζs v ((mem_closedBall_zero_iff.mp hv).trans hrδ)).differentiableAt (by simp))
    (fun v hv => (step1 v (mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hv).trans hrδ))).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) hC₂0))
    (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
  have hζ0 : ζ 0 = 0 := hΞ0 y hyε
  rw [hζ0, sub_zero, sub_zero] at step2
  have hsq : (d.F τ ^ (b / 2)) ^ 2 = d.F τ ^ b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hFτ]
    congr 1
    push_cast
    ring
  calc ‖Ξ (y, f y)‖ = ‖ζ (f y)‖ := rfl
    _ ≤ C₂ * r * ‖f y‖ := step2
    _ = C₂ * ‖f y‖ ^ 2 := by rw [hr]; ring
    _ ≤ C₂ * (Cb * d.F τ ^ (b / 2)) ^ 2 := by gcongr
    _ = C₂ * Cb ^ 2 * d.F τ ^ b := by rw [mul_pow, hsq]; ring

/-- Rule 3 for a valid collar. -/
public theorem smoothSubstitution_of_valid (d : FlatCollar) (hd : d.Valid) :
    d.SmoothSubstitution := by
  intro q S hS Ξ hΞ hΞ0
  exact smoothSubstitution_parts d hd q S hS Ξ hΞ hΞ0

end QS.FlatCollar
