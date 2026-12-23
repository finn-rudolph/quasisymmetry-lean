module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! `BinormalSliceRigidity`. A uniform lower bound for the squared row on a period.
The three coefficients may vary with the slice. Only independence at zero
and joint continuity of the tests are needed. -/

@[expose] public section

namespace QS.SliceDrift

open Filter Set Topology MeasureTheory

noncomputable section

abbrev Three := ℝ × ℝ × ℝ

def row (s r : ℝ → ℝ → ℝ) (t : ℝ) (a : Three) (l : ℝ) : ℝ :=
  a.1 - 2 * s t l * a.2.1 + r t l * a.2.2

def gram (L : ℝ) (s r : ℝ → ℝ → ℝ) (p : ℝ × Three) : ℝ :=
  ∫ l in (0 : ℝ)..L, row s r p.1 p.2 l ^ 2

variable {L : ℝ} {s r : ℝ → ℝ → ℝ} {U : Set ℝ}

theorem continuousOn_gram (hU : IsOpen U)
    (hs : ContinuousOn s.uncurry (U ×ˢ univ)) (hr : ContinuousOn r.uncurry (U ×ˢ univ)) :
    ContinuousOn (gram L s r) (U ×ˢ univ) := by
  let f := fun (p : ℝ × Three) (l : ℝ) => row s r p.1 p.2 l ^ 2
  have hf : ContinuousOn f.uncurry ((U ×ˢ univ) ×ˢ uIcc 0 L) := by
    have hin : MapsTo (fun z : (ℝ × Three) × ℝ => (z.1.1, z.2))
        ((U ×ˢ univ) ×ˢ uIcc 0 L) (U ×ˢ univ) := fun z hz => ⟨hz.1.1, trivial⟩
    have hc : ContinuousOn (fun z : (ℝ × Three) × ℝ => (z.1.1, z.2))
        ((U ×ˢ univ) ×ˢ uIcc 0 L) := by fun_prop
    exact ((continuousOn_fst.snd.fst.sub
      ((continuousOn_const.mul (hs.comp hc hin)).mul continuousOn_fst.snd.snd.fst)).add
      ((hr.comp hc hin).mul continuousOn_fst.snd.snd.snd)).pow 2
  exact (ContDiffOn.parametric_intervalIntegral (μ := volume) (f := f) (n := 0)
    (hU.prod isOpen_univ) (contDiffOn_zero.mpr hf)).continuousOn

theorem gram_pos (hL : 0 < L) (hs : Continuous (s 0)) (hr : Continuous (r 0))
    (hsp : Function.Periodic (s 0) L) (hrp : Function.Periodic (r 0) L)
    (hind : ∀ a, (∀ l, row s r 0 a l = 0) → a = 0) (a : Three) (ha : a ≠ 0) :
    0 < gram L s r (0,a) := by
  have hx : ∃ l, row s r 0 a l ≠ 0 := not_forall.mp fun h => ha (hind a h)
  obtain ⟨l, hl⟩ := hx
  have hp : Function.Periodic (row s r 0 a) L := by
    intro x
    simp only [row, hsp x, hrp x]
  obtain ⟨y, hy, he⟩ := hp.exists_mem_Ico₀ hL l
  have hc : Continuous (fun x => row s r 0 a x ^ 2) := by unfold row; fun_prop
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    (continuousOn_const (c := (0 : ℝ))) hc.continuousOn (fun _ _ => sq_nonneg _)
    ⟨y, Ico_subset_Icc_self hy, sq_pos_of_ne_zero (he ▸ hl)⟩
  simpa [gram] using h

theorem gram_scale (t : ℝ) (a : Three) (c : ℝ) :
    gram L s r (t,c • a) = c ^ 2 * gram L s r (t,a) := by
  unfold gram
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro l _
  simp only [row, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem gram_lower (hL : 0 < L) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hs : ContinuousOn s.uncurry (U ×ˢ univ)) (hr : ContinuousOn r.uncurry (U ×ˢ univ))
    (hsp : Function.Periodic (s 0) L) (hrp : Function.Periodic (r 0) L)
    (hind : ∀ a, (∀ l, row s r 0 a l = 0) → a = 0) :
    ∃ m > 0, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a, m * ‖a‖ ^ 2 ≤ gram L s r (t,a) := by
  have hfix : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn f.uncurry (U ×ˢ univ) → Continuous (f 0) :=
    fun hf => continuousOn_univ.mp (hf.comp (f := fun l : ℝ => ((0 : ℝ),l))
      (by fun_prop) (fun _ _ => ⟨h0, trivial⟩))
  have hc := continuousOn_gram (L := L) hU hs hr
  have hsph := isCompact_sphere (0 : Three) 1
  have hc0 : ContinuousOn (fun a => gram L s r (0,a)) (Metric.sphere 0 1) :=
    hc.comp (f := fun a : Three => ((0 : ℝ),a)) (by fun_prop) (fun _ _ => ⟨h0,trivial⟩)
  obtain ⟨m, hm, hmin⟩ := hsph.exists_forall_le' hc0 (a := 0) (fun a ha =>
    gram_pos hL (hfix hs) (hfix hr) hsp hrp hind a (by
      rw [mem_sphere_zero_iff_norm] at ha
      exact norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)))
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a ∈ Metric.sphere 0 1, m/2 < gram L s r (t,a) := by
    apply hsph.eventually_forall_of_forall_eventually
    intro a ha
    exact (hc.continuousAt ((hU.prod isOpen_univ).mem_nhds
      (show ((0 : ℝ),a) ∈ U ×ˢ univ from ⟨h0,trivial⟩))).eventually
      (lt_mem_nhds (by linarith [hmin a ha] : m/2 < gram L s r (0,a)))
  refine ⟨m/2, by linarith, ?_⟩
  filter_upwards [he] with t ht a
  by_cases ha : a = 0
  · simp [ha, gram, row]
  have h := (ht (‖a‖⁻¹ • a) (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm ha))).le
  have heq := gram_scale (L := L) (s := s) (r := r) t (‖a‖⁻¹ • a) ‖a‖
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr ha)] at heq
  rw [heq, mul_comm]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end

end QS.SliceDrift
