module

public import QS.Proofs.FlatFrontierMixed
public import QS.Proofs.FlatFrontierPeriodicBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Escape a turn in bounded scaled distance. A single application
of the mean value theorem suffices, without continuing the roots. -/

public section

namespace QS.FrontierOrbit

open Set Filter Topology FrontierStrip
open scoped ContDiff

theorem nearby {f : ℝ → ℝ} {D C Λ : ℝ} (hd : 1 ≤ D) (hc : 0 < C)
    (hf : Differentiable ℝ f) (hn : ∀ t, 1 ≤ D * (|f t| + |deriv f t|))
    (hl : 4 * D * C ≤ Λ) (x : ℝ) :
    ∃ t ≤ x, Λ * (x-t) ≤ 4 * D * C ∧ C ≤ Λ * |f t| := by
  have hd' := zero_lt_one.trans_le hd
  let a := 4 * D * C
  have ha : 0 < a := by unfold a; positivity
  have hp := ha.trans_le hl
  let y := x - a/Λ
  have hy : y < x := sub_lt_self _ (div_pos ha hp)
  have he : x-y = a/Λ := sub_sub_cancel _ _
  have he' : Λ * (x-y) = a := by rw [he,mul_div_cancel₀ _ hp.ne']
  by_contra h
  have hs (t) (ht : t ∈ Icc y x) : Λ * |f t| < C := lt_of_not_ge
    fun h' => h ⟨t,ht.2,le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left ht.1 _) hp.le) he'.le,h'⟩
  obtain ⟨t,ht,hder⟩ := exists_deriv_eq_slope f hy hf.continuous.continuousOn hf.differentiableOn
  have h1 := hs t (Ioo_subset_Icc_self ht)
  have h2 := add_lt_add (hs x (right_mem_Icc.mpr hy.le)) (hs y (left_mem_Icc.mpr hy.le))
  have h3 : a * |deriv f t| < C+C := by
    rw [hder,abs_div,abs_of_pos (sub_pos.mpr hy),← he',mul_assoc,
      mul_div_cancel₀ _ (sub_pos.mpr hy).ne']
    exact lt_of_le_of_lt (by rw [← mul_add]; gcongr; exact abs_sub _ _) h2
  have h4 : 4 * D * |deriv f t| < 2 := by
    apply lt_of_mul_lt_mul_right _ hc.le
    unfold a at h3
    linarith
  have h5 : 4 * D * |f t| < 1 := by
    apply lt_of_mul_lt_mul_right _ hc.le
    have H := (mul_le_mul_of_nonneg_right hl (abs_nonneg (f t))).trans_lt h1
    linarith
  linarith [hn t]

theorem good_arcs {s : Plane → ℝ} {L ε : ℝ} (hs : SmoothPeriod ε L s)
    (hL : 0 < L) (hε : 0 < ε) (hn : ∀ t : ℝ, s (0,t) = 0 → dm s (0,t) ≠ 0) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ η ∈ Ioc 0 ε, ∀ x ∈ Icc 0 η, ∀ C > 0, ∀ Λ : ℝ, 4*D*C ≤ Λ →
      ∀ m : ℝ, ∃ t ≤ m, Λ * (m-t) ≤ 4*D*C ∧ C ≤ Λ * |s (x,t)| := by
  let g (y : Plane) := s y ^ 2 + dm s y ^ 2
  have hd := hs.lift.partialM hε
  have hg : SmoothPeriod ε L g :=
    ⟨fun y hy => ((hs.smooth _ hy).pow 2).add ((hd.smooth _ hy).pow 2),fun y hy => by
      unfold g; rw [hs.step _ hy,hd.step _ hy]⟩
  have hpos (t : ℝ) : 0 < g (0,t) := by
    by_cases h : s (0,t) = 0
    · simpa [g,h] using sq_pos_of_ne_zero (hn t h)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  obtain ⟨D,hD,η,hη,hb⟩ := hg.lower hL hε (fun t => (hpos t).ne')
  refine ⟨D,hD,η,hη,fun x hx C hC Λ hΛ m =>
    nearby hD hC (hs.along ⟨hx.1,hx.2.trans hη.2⟩) ?_ hΛ m⟩
  intro t
  change 1 ≤ D * (|s (x,t)| + |dm s (x,t)|)
  by_cases he : 1 ≤ |s (x,t)| + |dm s (x,t)|
  · exact one_le_mul_of_one_le_of_one_le hD he
  have H := hb x hx t
  rw [abs_of_nonneg (by unfold g; positivity : 0 ≤ g (x,t))] at H
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hD))
  unfold g
  nlinarith [abs_nonneg (s (x,t)),abs_nonneg (dm s (x,t)),sq_abs (s (x,t)),sq_abs (dm s (x,t))]

end QS.FrontierOrbit
