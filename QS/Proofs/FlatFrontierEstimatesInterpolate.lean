module

public import QS.Statements.FlatFrontierEstimates
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.JoinInterpolation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.LeftRightNhds

/-! Interpolation in the coordinate strips `[0, τ] × ℝ²`. A first difference with a second derivative
error, used twice, improves the exponent to `n / (n + 2)` at step `n`. The cone condition of
`JoinInterpolation` follows by moving inwards in `r` from the nearer side of the strip. -/

namespace QS.FlatCollar

open Set Filter Topology
open scoped ContDiff

section Interp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ × ℝ × ℝ → E}

/-- Uniform estimate on short strips with exponent `a`. -/
abbrev SBound (F : ℝ → ℝ) (a : ℝ) {E : Type} [NormedAddCommGroup E] (g : ℝ × ℝ × ℝ → E) : Prop :=
  JoinInterpolation.Single.Bound strip F a g

/-- The estimate up to any positive loss of exponent. -/
abbrev SOrder (F : ℝ → ℝ) (a : ℝ) {E : Type} [NormedAddCommGroup E] (g : ℝ × ℝ × ℝ → E) : Prop :=
  JoinInterpolation.Single.Order strip F a g

/-- Smooth on the strip of width `ε'`, with every derivative bounded there. -/
def Good (ε' : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × ℝ × ℝ → E) : Prop :=
  (∀ y ∈ strip ε', ContDiffAt ℝ ∞ g y) ∧
    ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ strip ε', ‖iteratedFDeriv ℝ j g y‖ ≤ C

open JoinInterpolation.Single (bound_iff order_iff)

omit [NormedSpace ℝ E] in
theorem SBound.order {F : ℝ → ℝ} {a : ℝ} (h : SBound F a g) (hf : JoinInterpolation.Rapid F) : SOrder F a g :=
  fun _ hb hba => bound_iff.mpr ((bound_iff.mp h).weaken hf hb.le hba.le)

/-- The cone condition of the coordinate strips: move inwards in `r`. -/
theorem strip_cone {τ : ℝ} {x : ℝ × ℝ × ℝ} (hx : x ∈ strip τ) :
    ∃ v : ℝ × ℝ × ℝ, ‖v‖ ≤ 1 ∧ ∀ w : ℝ × ℝ × ℝ, ‖w‖ ≤ 1 / 4 → ∀ t ∈ Icc 0 (τ / 4),
      segment ℝ x (x + t • (v + w)) ⊆ strip τ := by
  have hconv : Convex ℝ (strip τ) := (convex_Icc 0 τ).prod convex_univ
  have hw1 : ∀ w : ℝ × ℝ × ℝ, ‖w‖ ≤ 1 / 4 → -(1 / 4) ≤ w.1 ∧ w.1 ≤ 1 / 4 := by
    intro w hw
    have := norm_fst_le w
    rw [Real.norm_eq_abs] at this
    exact abs_le.mp (this.trans hw)
  have hx1 := hx.1
  by_cases h : x.1 ≤ τ / 2
  · refine ⟨(1, 0, 0), by simp [Prod.norm_def], fun w hw t ht => hconv.segment_subset hx ?_⟩
    obtain ⟨w1, w2⟩ := hw1 w hw
    have p1 : 0 ≤ t * (1 + w.1) := mul_nonneg ht.1 (by linarith)
    have p2 : t * (1 + w.1) ≤ τ / 4 * (5 / 4) := by nlinarith [ht.1, ht.2]
    refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp <;> nlinarith [hx1.1]
  · push Not at h
    refine ⟨(-1, 0, 0), by simp [Prod.norm_def], fun w hw t ht => hconv.segment_subset hx ?_⟩
    obtain ⟨w1, w2⟩ := hw1 w hw
    have p1 : 0 ≤ t * (1 - w.1) := mul_nonneg ht.1 (by linarith)
    have p2 : t * (1 - w.1) ≤ τ / 4 * (5 / 4) := by nlinarith [ht.1, ht.2]
    refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp <;> nlinarith [hx1.2]

variable {a b c ε' : ℝ} {F : ℝ → ℝ}

theorem cone : JoinInterpolation.Cone strip :=
  ⟨1, one_pos, 1/4, by norm_num, Eventually.of_forall fun _ _ hx => strip_cone hx⟩

theorem s_jets (hε' : 0 < ε') (hf : JoinInterpolation.Rapid F) (j : ℕ)
    (hg : Good ε' g) (ho : SOrder F a g) :
    SOrder F a (iteratedFDeriv ℝ j g) := by
  have h : JoinInterpolation.Smooth strip (fun _ : Unit => g) := by
    refine ⟨?_, fun k => ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hε'] with τ hτ _ _ hy
      exact hg.1 _ (strip_mono' hτ.2.le hy)
    obtain ⟨C,hC⟩ := hg.2 k
    refine ⟨C, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε'] with τ hτ _ _ hy
    exact hC _ (strip_mono' hτ.2.le hy)
  exact order_iff.mpr (JoinInterpolation.jets cone hf j h (order_iff.mp ho))

/-- Finitely many orders at once. -/
theorem s_jets_upto (hf : JoinInterpolation.Rapid F) (hbd : ∀ i : ℕ, SBound F a (iteratedFDeriv ℝ i g))
    (j : ℕ) : ∃ L ≥ 0, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ y ∈ strip τ, ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i g y‖ ≤ L * F τ ^ a := by
  simpa only [forall_const] using JoinInterpolation.jets_upto
    (D := strip) (g := fun _ : Unit => g) (a := a) hf (fun i => bound_iff.mp (hbd i)) j

end Interp

/-! ### Interpolation for the departure -/

/-- Slab maxima are nonnegative. -/
public theorem F_nonneg_of_valid (d : FlatCollar) (hd : d.Valid) :
    ∀ τ ∈ Ioc 0 d.ε, 0 ≤ d.F τ := by
  intro τ hτ
  obtain ⟨x, -, hx⟩ := (hd.maximum τ hτ).1
  rw [← hx]
  exact norm_nonneg _

/-- The slab sizes of a valid collar are rapid. -/
theorem srapid_of_valid (d : FlatCollar) (hd : d.Valid) : JoinInterpolation.Rapid d.F := by
  have hε := hd.width
  refine ⟨?_, fun n => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hε] with τ hτ
    obtain ⟨x, -, hx⟩ := (hd.maximum τ ⟨hτ.1, hτ.2.le⟩).1
    rw [← hx]; exact norm_nonneg _
  · obtain ⟨C, hC, h⟩ := departure_flat_of_valid d hd (n + 1)
    filter_upwards [Ioo_mem_nhdsGT hε, Ioo_mem_nhdsGT (inv_pos.mpr hC)] with τ hτ hτC
    have h1 := h τ ⟨hτ.1, hτ.2.le⟩
    have hCτ : C * τ ≤ 1 :=
      calc C * τ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left hτC.2.le hC.le
        _ = 1 := mul_inv_cancel₀ hC.ne'
    calc d.F τ ≤ C * τ ^ (n + 1) := h1
      _ = (C * τ) * τ ^ n := by ring
      _ ≤ 1 * τ ^ n := mul_le_mul_of_nonneg_right hCτ (pow_nonneg hτ.1.le n)
      _ = τ ^ n := one_mul _

/-- The departure bound for a valid collar. -/
public theorem departure_bound_of_valid (d : FlatCollar) (hd : d.Valid) :
    d.VectorBound 1 d.departure := by
  intro i
  have hε := hd.width
  have hε2 : 0 < d.ε / 2 := by linarith
  have hV := hd.frontier.band.label.isOpen
  have hf : ContDiffOn ℝ ∞ (fun x => ((d.departure x i : ℝ) : ℂ)) d.V :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn (departure_smooth d hd))
  set g : ℝ × ℝ × ℝ → ℂ := fun y => ((d.departure (d.χ y) i : ℝ) : ℂ) with hgdef
  have hgs : ∀ y ∈ strip (d.ε / 2), ContDiffAt ℝ ∞ g y := fun y hy =>
    contDiffAt_comp_chart d hd hV hd.sub hf (mem_box_of_strip d hd (by linarith) hy)
  have hgood : Good (d.ε / 2) g := ⟨hgs, fun j => chart_bound d hd hV hd.sub hf j⟩
  have hr := srapid_of_valid d hd
  have h0 : SBound d.F 1 g := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with τ hτ y hy
    rw [Real.rpow_one, one_mul]
    have hmax := (hd.maximum τ ⟨hτ.1, hτ.2.le⟩).2 ⟨d.χ y, ⟨y, hy, rfl⟩, rfl⟩
    calc ‖g y‖ = |d.departure (d.χ y) i| := by simp [hgdef]
      _ ≤ ‖d.departure (d.χ y)‖ := by
          have := PiLp.norm_apply_le (d.departure (d.χ y)) i
          rwa [Real.norm_eq_abs] at this
      _ ≤ d.F τ := hmax
  have hjets : ∀ j, SOrder d.F 1 (iteratedFDeriv ℝ j g) :=
    fun j => s_jets hε2 hr j hgood (h0.order hr)
  refine ⟨⟨d.ε / 2, ⟨hε2, by linarith⟩, ?_⟩, ?_⟩
  · rintro _ rfl y hy
    exact hgs y hy
  · intro j γ h0' h1 _
    obtain ⟨L, hL, hev⟩ := s_jets_upto hr (fun i => hjets i (1 - γ) (by linarith) (by linarith)) j
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    refine ⟨L + 1, by linarith, min (u / 2) d.ε, ⟨lt_min (by linarith [hu.out]) hε,
      min_le_right _ _⟩, ?_⟩
    rintro τ hτ _ rfl y hy k hk
    have hτu : τ ∈ Ioo 0 u := ⟨hτ.1, by linarith [hτ.2.trans (min_le_left _ _), hu.out]⟩
    have hFτ : 0 ≤ d.F τ ^ (1 - γ) := by
      have := F_nonneg_of_valid d hd τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
      positivity
    exact (hsub hτu y hy k hk).trans (mul_le_mul_of_nonneg_right (by linarith) hFτ)

/-- Interpolation for one signal: smooth with bounded derivatives on the
half strip, and of size `F^{1-γ}` on short strips for every `γ`, gives `𝔏`. -/
public theorem bound_one_of_order (d : FlatCollar) (hd : d.Valid) {g : Signal}
    (hgs : ∀ y ∈ strip (d.ε / 2), ContDiffAt ℝ ∞ g y)
    (hgb : ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ strip (d.ε / 2), ‖iteratedFDeriv ℝ j g y‖ ≤ C)
    (h0 : ∀ γ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∃ η > 0, ∀ τ ∈ Ioc 0 η, ∀ y ∈ strip τ,
      ‖g y‖ ≤ C * d.F τ ^ (1 - γ)) :
    d.Bound 1 {g} := by
  have hε := hd.width
  have hε2 : 0 < d.ε / 2 := by linarith
  have hgood : Good (d.ε / 2) g := ⟨hgs, hgb⟩
  have hr := srapid_of_valid d hd
  have hord : SOrder d.F 1 g := by
    intro b hb hb1
    obtain ⟨C, η, hη, h⟩ := h0 (1 - b) ⟨by linarith, by linarith⟩
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hη, Ioo_mem_nhdsGT hε] with τ hτ hτε y hy
    have hF : 0 ≤ d.F τ ^ b := Real.rpow_nonneg (F_nonneg_of_valid d hd τ ⟨hτε.1, hτε.2.le⟩) b
    have := h τ ⟨hτ.1, hτ.2.le⟩ y hy
    rw [show (1 : ℝ) - (1 - b) = b by ring] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hF)
  have hjets : ∀ j, SOrder d.F 1 (iteratedFDeriv ℝ j g) :=
    fun j => s_jets hε2 hr j hgood hord
  refine ⟨⟨d.ε / 2, ⟨hε2, by linarith⟩, ?_⟩, ?_⟩
  · rintro _ rfl y hy
    exact hgs y hy
  · intro j γ h0' h1 _
    obtain ⟨L, hL, hev⟩ := s_jets_upto hr (fun i => hjets i (1 - γ) (by linarith) (by linarith)) j
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    refine ⟨L + 1, by linarith, min (u / 2) d.ε, ⟨lt_min (by linarith [hu.out]) hε,
      min_le_right _ _⟩, ?_⟩
    rintro τ hτ _ rfl y hy k hk
    have hτu : τ ∈ Ioo 0 u := ⟨hτ.1, by linarith [hτ.2.trans (min_le_left _ _), hu.out]⟩
    have hFτ : 0 ≤ d.F τ ^ (1 - γ) := by
      have := F_nonneg_of_valid d hd τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
      positivity
    exact (hsub hτu y hy k hk).trans (mul_le_mul_of_nonneg_right (by linarith) hFτ)
/-- Interpolation for a uniform family of signals: uniformly smooth on a strip, each derivative
uniformly bounded on short strips, and of size `F^b` on short strips for every `b < k`,
gives the class of order `k`. -/
public theorem bound_of_family (d : FlatCollar) (hd : d.Valid) {k : ℝ} (S : Set Signal)
    {ε' : ℝ} (hε' : 0 < ε') (hε'ε : ε' ≤ d.ε)
    (hs : ∀ f ∈ S, ∀ y ∈ strip ε', ContDiffAt ℝ ∞ f y)
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∃ η > 0, ∀ τ ∈ Ioc 0 η, ∀ f ∈ S, ∀ y ∈ strip τ,
      ‖iteratedFDeriv ℝ j f y‖ ≤ C)
    (h0 : ∀ b : ℝ, 0 < b → b < k → ∃ C : ℝ, ∃ η > 0, ∀ τ ∈ Ioc 0 η, ∀ f ∈ S, ∀ y ∈ strip τ,
      ‖f y‖ ≤ C * d.F τ ^ b) :
    d.Bound k S := by
  set g : S → Signal := fun f => f.1 with hgdef
  have hgood : JoinInterpolation.Smooth strip g := ⟨by
    filter_upwards [Ioo_mem_nhdsGT hε'] with τ hτ q _ hy
    exact hs q.1 q.2 _ (strip_mono' hτ.2.le hy), fun j => by
    obtain ⟨C, η, hη, hC⟩ := hb j
    refine ⟨C, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hη] with τ hτ q y hy
    exact hC τ ⟨hτ.1, hτ.2.le⟩ q.1 q.2 y hy⟩
  have hr := srapid_of_valid d hd
  have hε := hd.width
  have hord : JoinInterpolation.Order strip d.F k g := by
    intro b hb0 hbk
    obtain ⟨C, η, hη, h⟩ := h0 b hb0 hbk
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hη, Ioo_mem_nhdsGT hε] with τ hτ hτε q y hy
    have hF : 0 ≤ d.F τ ^ b := Real.rpow_nonneg (F_nonneg_of_valid d hd τ ⟨hτε.1, hτε.2.le⟩) b
    exact (h τ ⟨hτ.1, hτ.2.le⟩ q.1 q.2 y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hF)
  have hjets : ∀ l, JoinInterpolation.Order strip d.F k (fun q => iteratedFDeriv ℝ l (g q)) :=
    fun l => JoinInterpolation.jets cone hr l hgood hord
  refine ⟨⟨ε', ⟨hε', hε'ε⟩, fun f hf y hy => hs f hf y hy⟩, ?_⟩
  intro j γ h0' _ hγk
  obtain ⟨L, hL, hev⟩ := JoinInterpolation.jets_upto hr (fun l => hjets l (k - γ) (by linarith) (by linarith)) j
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨L + 1, by linarith, min (u / 2) d.ε, ⟨lt_min (by linarith [hu.out]) hε,
    min_le_right _ _⟩, ?_⟩
  intro τ hτ f hf y hy l hl
  have hτu : τ ∈ Ioo 0 u := ⟨hτ.1, by linarith [hτ.2.trans (min_le_left _ _), hu.out]⟩
  have hFτ : 0 ≤ d.F τ ^ (k - γ) := by
    have := F_nonneg_of_valid d hd τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
    positivity
  exact (hsub hτu ⟨f, hf⟩ y hy l hl).trans (mul_le_mul_of_nonneg_right (by linarith) hFτ)

end QS.FlatCollar
