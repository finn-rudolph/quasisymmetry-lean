module

public import QS.Lib.ParticularAlgMajorant
public import Mathlib.Analysis.Analytic.Basic
import QS.Lib.MagneticTimeSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Smooth solutions of finite polynomial systems are real analytic.
For a rational system, add variables for the reciprocals of its nonzero
denominators. The proof uses a uniform geometric estimate on the Taylor
coefficients about every point of a small interval. -/

@[expose] public section

namespace QS.ParticularAlg

open PowerSeries TaylorField Majorant Filter Topology Metric
open scoped ContDiff

/-- Polynomial expressions in the functions of a family, up to equality
on the open set. Coefficients are fixed real numbers. -/
inductive PolyOn {ι : Type*} (u : ι → ℝ → ℝ) (J : Set ℝ) : (ℝ → ℝ) → Prop
  | var (i : ι) : PolyOn u J (u i)
  | const (c : ℝ) : PolyOn u J (fun _ => c)
  | add {f g} : PolyOn u J f → PolyOn u J g → PolyOn u J (fun t => f t + g t)
  | mul {f g} : PolyOn u J f → PolyOn u J g → PolyOn u J (fun t => f t * g t)
  | congr {f g} : PolyOn u J f → Set.EqOn f g J → PolyOn u J g

variable {ι : Type*} {u : ι → ℝ → ℝ} {J : Set ℝ} {f g : ℝ → ℝ}

theorem PolyOn.neg (hf : PolyOn u J f) : PolyOn u J (fun t => -f t) :=
  ((PolyOn.const (-1)).mul hf).congr fun _ _ => neg_one_mul _

theorem PolyOn.sub (hf : PolyOn u J f) (hg : PolyOn u J g) :
    PolyOn u J (fun t => f t - g t) :=
  hf.add hg.neg |>.congr fun _ _ => (sub_eq_add_neg _ _).symm

theorem PolyOn.pow (hf : PolyOn u J f) (m : ℕ) : PolyOn u J (fun t => f t ^ m) := by
  induction m with
  | zero => simpa using (PolyOn.const (u := u) (J := J) 1)
  | succ m ih => simpa only [pow_succ] using ih.mul hf

private theorem estimate (ho : IsOpen J) (hs : ∀ i, ContDiffOn ℝ ∞ (u i) J)
    {A : ℝ} (hA : 0 ≤ A) (hf : PolyOn u J f) :
    (∀ t ∈ J, ContDiffAt ℝ ∞ f t) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ J, ∀ (m : ℕ) (R : ℝ), 0 ≤ R →
      (∀ i, Bound m R A (taylorSeries (u i) t)) → Bound m R B (taylorSeries f t) := by
  induction hf with
  | var i =>
    exact ⟨fun _ ht => (hs i).contDiffAt (ho.mem_nhds ht), A, hA, fun _ _ _ _ _ h => h i⟩
  | const c =>
    refine ⟨fun _ _ => contDiffAt_const, 2 * ‖c‖, by positivity, ?_⟩
    intro t _ m R hR _
    rw [taylorSeries_const]
    exact const_bound hR c
  | add _ _ ih ig =>
    obtain ⟨hf, B, hb, hB⟩ := ih
    obtain ⟨hg, C, hc, hC⟩ := ig
    refine ⟨fun t ht => (hf t ht).add (hg t ht), B + C, by positivity, ?_⟩
    intro t ht m R hR h
    rw [taylorSeries_add (hf t ht) (hg t ht)]
    exact (hB t ht m R hR h).add (hC t ht m R hR h)
  | mul _ _ ih ig =>
    obtain ⟨hf, B, hb, hB⟩ := ih
    obtain ⟨hg, C, hc, hC⟩ := ig
    refine ⟨fun t ht => (hf t ht).mul (hg t ht), 8 * B * C, by positivity, ?_⟩
    intro t ht m R hR h
    rw [taylorSeries_mul (hf t ht) (hg t ht)]
    exact Bound.mul hR hb hc (hB t ht m R hR h) (hC t ht m R hR h)
  | congr _ he ih =>
    obtain ⟨hf, B, hb, hB⟩ := ih
    have h := fun t ht => eventuallyEq_of_mem (ho.mem_nhds (x := t) ht) (@he)
    refine ⟨fun t ht => (hf t ht).congr_of_eventuallyEq (h t ht).symm, B, hb, ?_⟩
    intro t ht m R hR hu
    rw [← taylorSeries_congr (h t ht)]
    exact hB t ht m R hR hu

private theorem next_coeff {A B R t : ℝ} {m : ℕ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (h : 3 * B ≤ A * R) (hd : Bound m R B (taylorSeries (deriv f) t)) :
    ‖coeff (m+1) (taylorSeries f t)‖ ≤ A * R ^ (m+1) * w (m+1) := by
  rw [coeff_succ_taylorSeries, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)]
  calc
    _ ≤ ‖coeff m (taylorSeries (deriv f) t)‖ :=
      div_le_self (norm_nonneg _) (by simp)
    _ ≤ B * R ^ m * w m := hd m le_rfl
    _ ≤ B * R ^ m * (3 * w (m+1)) :=
      mul_le_mul_of_nonneg_left (ratio m) (by positivity)
    _ = 3 * B * (R ^ m * w (m+1)) := by ring
    _ ≤ A * R * (R ^ m * w (m+1)) :=
      mul_le_mul_of_nonneg_right h (mul_nonneg (pow_nonneg hR _) (pos _).le)
    _ = _ := by ring

private theorem uniform_coeff [Finite ι] (ho : IsOpen J) (hs : ∀ i, ContDiffOn ℝ ∞ (u i) J)
    (hd : ∀ i, PolyOn u J (deriv (u i))) {A : ℝ} (ha : 1 ≤ A) :
    ∃ R > 0, ∀ t ∈ J, (∀ i, 2 * ‖u i t‖ ≤ A) → ∀ m i, Bound m R A (taylorSeries (u i) t) := by
  have ha' : 0 ≤ A := by linarith
  choose B hb hB using fun i => (estimate ho hs ha' (hd i)).2
  obtain ⟨L, hL⟩ := (Set.finite_range B).bddAbove
  let R := 1 + 3 * |L|
  have hR : 0 < R := by unfold R; positivity
  have h : ∀ i, 3 * B i ≤ A * R := by
    intro i
    refine le_trans ?_ (le_mul_of_one_le_left hR.le ha)
    unfold R
    linarith [hL (Set.mem_range_self i), le_abs_self L]
  refine ⟨R, hR, ?_⟩
  intro t ht h0 m
  induction m with
  | zero =>
    intro i n hn
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries, pow_zero, mul_one]
    unfold w
    push_cast
    linarith [h0 i]
  | succ m ih =>
    intro i n hn
    rcases Nat.eq_or_lt_of_le hn with rfl | hn
    · exact next_coeff (hb i) hR.le (h i) (hB i t ht m R hR.le ih)
    · exact ih i n (Nat.le_of_lt_succ hn)

/-- Analyticity of a smooth trajectory of an autonomous polynomial system.
The data only have to satisfy the system on the given open set. -/
theorem analytic_polynomial_ode [Finite ι] (ho : IsOpen J)
    (hs : ∀ i, ContDiffOn ℝ ∞ (u i) J) (hd : ∀ i, PolyOn u J (deriv (u i))) :
    ∀ i, AnalyticOnNhd ℝ (u i) J := by
  intro i t ht
  obtain ⟨L, hL⟩ := (Set.finite_range (fun j => 2 * ‖u j t‖)).bddAbove
  let A := 1 + |L|
  have ha : 1 ≤ A := by unfold A; simp
  have hs' : ∀ᶠ s in 𝓝 t, ∀ j, 2 * ‖u j s‖ < A := by
    apply eventually_all.mpr
    intro j
    have h : 2 * ‖u j t‖ < A := by
      have hh : 2 * ‖u j t‖ ≤ L := hL (Set.mem_range_self j)
      unfold A
      linarith [le_abs_self L]
    have hc := ((hs j).continuousOn.continuousAt (ho.mem_nhds ht)).norm
    exact (continuousAt_const.mul hc).eventually (gt_mem_nhds h)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds ht) hs')
  obtain ⟨R, hR, hbound⟩ := uniform_coeff ho hs hd ha
  refine MagneticTime.analyticAt_of_iteratedDeriv_bound (C := A) hr hR
    ((hs i).mono fun _ hl => (hball hl).1) ?_
  intro n s h
  have h1 := hbound s (hball h).1 (fun j => ((hball h).2 j).le) (n+1) i (n+1) le_rfl
  have ha' : 0 ≤ A := by linarith
  have h2 := h1.trans (mul_le_of_le_one_right (by positivity : 0 ≤ A * R ^ (n+1)) (small _))
  rw [coeff_taylorSeries, norm_div, Real.norm_of_nonneg (by positivity :
    (0 : ℝ) ≤ (n+1).factorial)] at h2
  exact ((div_le_iff₀ (by positivity : (0 : ℝ) < (n+1).factorial)).mp h2).trans_eq (by ring)

end QS.ParticularAlg
