module

public import QS.Proofs.SliceDriftGram
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! `BinormalSliceRigidity`. Propagation from a local balance law and one row with
three coefficients depending only on time. The density includes the square
of the error size. The row controls the two highest time derivatives in
that square, with no finite-order hypothesis at zero. -/

@[expose] public section

namespace QS.SliceDrift

open Filter Set Topology MeasureTheory intervalIntegral

noncomputable section

theorem vanish_near_zero {Z Z' : ℝ → ℝ} {K : ℝ} (h0 : Z 0 = 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Z (Z' t) t ∧ |Z' t| ≤ K * Z t ∧ 0 ≤ Z t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Z t = 0 := by
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have key (c : ℝ) (hc : |c| = 1) : Z (c * |t|) = 0 := by
    have hs (x : ℝ) (hx : x ∈ Icc 0 |t|) := hd (a := c * x) (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, hc, one_mul, abs_of_nonneg hx.1]
      exact lt_of_le_of_lt hx.2 ht)
    have hder (x : ℝ) (hx : x ∈ Icc 0 |t|) :
        HasDerivAt (fun y => Z (c * y)) (Z' (c*x) * c) x := by
      simpa only [mul_one, Function.comp_def] using! (hs x hx).1.comp x ((hasDerivAt_id' x).const_mul c)
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := fun y => Z (c*y)) (f' := fun y => Z' (c*y)*c) (K := K)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (by simpa using h0) ?_ |t| (right_mem_Icc.mpr (abs_nonneg t))
    intro x hx
    have hb := (hs x (Ico_subset_Icc_self hx)).2
    rw [Real.norm_eq_abs, abs_mul, hc, mul_one, Real.norm_eq_abs, abs_of_nonneg hb.2]
    exact hb.1
  rcases le_total 0 t with ht' | ht'
  · simpa [abs_of_nonneg ht'] using key 1 (by simp)
  · simpa [abs_of_nonpos ht'] using key (-1) (by simp)

variable {U : Set ℝ} {L : ℝ} {f g : ℝ → ℝ → ℝ}

theorem at_time (hf : ContinuousOn f.uncurry (U ×ˢ univ)) {t : ℝ} (ht : t ∈ U) :
    Continuous (f t) :=
  continuousOn_univ.mp (hf.comp (f := fun l : ℝ => (t,l))
    (by fun_prop) (fun _ _ => ⟨ht, trivial⟩))

theorem total_deriv (hf : ContinuousOn f.uncurry (U ×ˢ univ))
    (hg : ContinuousOn g.uncurry (U ×ˢ univ))
    (hd : ∀ t ∈ U, ∀ l, HasDerivAt (fun x => f x l) (g t l) t)
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun x => ∫ l in (0 : ℝ)..L, f x l) (∫ l in (0 : ℝ)..L, g t l) t := by
  have heq (x : ℝ) (hx : x ∈ U) (l : ℝ) :
      fderiv ℝ (fun y => f y l) x = (1 : ℝ →L[ℝ] ℝ).smulRight (g x l) :=
    (hd x hx l).hasFDerivAt.fderiv
  have hc : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fun y => f y p.2) p.1)
      (U ×ˢ uIcc 0 L) := by
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn
      (hg.mono (prod_mono Subset.rfl (subset_univ _)))).congr fun p hp => heq _ hp.1 _
  have h := (hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (𝕜 := ℝ) (f := f)
    (hU.mem_nhds ht) (hf.mono (prod_mono Subset.rfl (subset_univ _)))
    (fun l _ x hx => (hd x hx l).differentiableAt.differentiableWithinAt) hc).hasDerivAt
  have hc' : Continuous (fun l => fderiv ℝ (fun y => f y l) t) := by
    simp_rw [heq t ht]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp (at_time hg ht)
  rw [ContinuousLinearMap.intervalIntegral_apply (hc'.intervalIntegrable _ _)] at h
  simpa only [heq t ht, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, one_smul] using h

theorem balance_bound {g j j' f : ℝ → ℝ} {A B : ℝ} (hL : 0 < L)
    (hf : Continuous f) (hg : Continuous g) (hj' : Continuous j')
    (hj : ∀ l, HasDerivAt j (j' l) l) (hp : j L = j 0)
    (h : ∀ l ∈ Icc 0 L, |g l - j' l| ≤ A * f l + B) :
    |∫ l in (0 : ℝ)..L, g l| ≤ A * (∫ l in (0 : ℝ)..L, f l) + L * B := by
  have hflux := integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (fun l _ => hj l) (hj'.intervalIntegrable _ _)
  rw [hp, sub_self] at hflux
  have hest := norm_integral_le_of_norm_le (μ := volume) (f := fun l => g l - j' l)
    (g := fun l => A * f l + B) hL.le (Eventually.of_forall fun l hl => by
      rw [Real.norm_eq_abs]; exact h l (Ioc_subset_Icc_self hl))
    (((continuous_const.mul hf).add continuous_const).intervalIntegrable _ _)
  rw [integral_sub (hg.intervalIntegrable _ _) (hj'.intervalIntegrable _ _),
    hflux, sub_zero, Real.norm_eq_abs, intervalIntegral.integral_add (f := fun l => A*f l) (g := fun _ => B)
      ((continuous_const.mul hf).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hest
  exact hest

/-- Integrate the balance law on a period and apply the row bound and Gronwall. -/
theorem propagate {s r j j' : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {a : ℝ → Three}
    {A B : ℝ} (hL : 0 < L) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hf : ContinuousOn f.uncurry (U ×ˢ univ))
    (hg : ContinuousOn g.uncurry (U ×ˢ univ))
    (hj' : ContinuousOn j'.uncurry (U ×ˢ univ))
    (hs : ContinuousOn s.uncurry (U ×ˢ univ)) (hr : ContinuousOn r.uncurry (U ×ˢ univ))
    (hd : ∀ t ∈ U, ∀ l, HasDerivAt (fun x => f x l) (g t l) t)
    (hj : ∀ t ∈ U, ∀ l, HasDerivAt (j t) (j' t l) l)
    (hp : ∀ t ∈ U, j t L = j t 0)
    (hsp : Function.Periodic (s 0) L) (hrp : Function.Periodic (r 0) L)
    (hind : ∀ a, (∀ l, row s r 0 a l = 0) → a = 0)
    (hinit : ∀ l, f 0 l = 0)
    (hbound : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc 0 L, H t ^ 2 ≤ f t l ∧
      row s r t (a t) l ^ 2 ≤ B * f t l ∧ |g t l - j' t l| ≤ A * f t l + 2 * ‖a t‖ ^ 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), H t = 0 := by
  obtain ⟨m, hm, hlower⟩ := gram_lower hL hU h0 hs hr hsp hrp hind
  let Z := fun t => ∫ l in (0 : ℝ)..L, f t l
  have hmin : ∀ᶠ t in 𝓝 (0 : ℝ), L * H t ^ 2 ≤ Z t := by
    filter_upwards [hU.mem_nhds h0, hbound] with t ht h
    have hh := integral_mono_on (μ := volume) hL.le (intervalIntegrable_const (c := H t ^ 2))
      ((at_time hf ht).intervalIntegrable _ _) (fun l hl => (h l hl).1)
    simpa [Z] using hh
  have hZ : ∀ᶠ t in 𝓝 (0 : ℝ), Z t = 0 := by
    refine vanish_near_zero (K := A + 2*L*(B/m)) (Z' := fun t => ∫ l in (0 : ℝ)..L, g t l)
      (by simp [Z, hinit]) ?_
    filter_upwards [hU.mem_nhds h0, hlower, hbound, hmin] with t ht low h hpos
    have hst := at_time hs ht
    have hrt := at_time hr ht
    have hft := at_time hf ht
    have hc : Continuous (fun l => row s r t (a t) l ^ 2) := by unfold row; fun_prop
    have ha : ‖a t‖ ^ 2 ≤ B/m * Z t := by
      have hu := integral_mono_on (g := fun l => B * f t l) (μ := volume) hL.le (hc.intervalIntegrable _ _)
        ((continuous_const.mul hft).intervalIntegrable _ _) (fun l hl => (h l hl).2.1)
      rw [intervalIntegral.integral_const_mul] at hu
      have he : m * ‖a t‖ ^ 2 ≤ B * Z t := (low (a t)).trans hu
      rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm]
      exact he
    refine ⟨total_deriv hf hg hd hU ht, ?_, le_trans (by positivity) hpos⟩
    have hb := balance_bound (A := A) (B := 2 * ‖a t‖ ^ 2) hL hft
      (at_time hg ht) (at_time hj' ht) (hj t ht) (hp t ht) (fun l hl => (h l hl).2.2)
    refine hb.trans ?_
    change A * Z t + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left ha hL.le]
  filter_upwards [hmin, hZ] with t ht hz
  rw [hz] at ht
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right ht hL) (sq_nonneg _))

end

end QS.SliceDrift
