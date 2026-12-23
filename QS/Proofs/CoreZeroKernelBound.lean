module

public import QS.Proofs.CoreZeroKernelRow
public import QS.Proofs.CoreZeroCoords
import QS.Lib.PeriodicMean
import QS.Proofs.AngularDefectFlow
import QS.Proofs.CoreVariationBound
import QS.Proofs.CoreVariationRows
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds on the averaging kernel by the original full-orbit energy, uniformly in the initial
phase of evaluation. -/

public section

namespace QS.CoreZero

open Set CoreVariation Filter Topology
open scoped ContDiff

/-- The square of a unit-interval integral is bounded by the integral
of any continuous majorant of the square. -/
theorem average_sq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ t ∈ Icc 0 1, f t ^ 2 ≤ g t) :
    (∫ t in (0 : ℝ)..1, f t)^2 ≤ ∫ t in (0 : ℝ)..1, g t := by
  let m := ∫ t in (0 : ℝ)..1, f t
  have hc : Continuous (fun t => 2 * m * f t) := continuous_const.mul hf
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((hc.sub (continuous_const (y := m^2))).intervalIntegrable 0 1)
    (hg.intervalIntegrable 0 1) (fun t ht => by
      change 2 * m * f t - m^2 ≤ g t
      nlinarith [sq_nonneg (m - f t), hle t ht])
  erw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul] at h
  change 2 * m * m - m^2 ≤ _ at h
  change m^2 ≤ _
  linarith

theorem controlled_average {f g : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hf : Continuous f) (hg : Continuous g) (hp : Function.Periodic g period)
    (v : ℝ) (hle : ∀ t ∈ Icc 0 1, |f t| ≤ C * g (t * period + v)) :
    |∫ t in (0 : ℝ)..1, f t| ≤ C * Real.sqrt (energy g) := by
  have hcont : Continuous (fun t => C^2 * g (t * period + v)^2) :=
    continuous_const.mul ((hg.comp ((continuous_id.mul continuous_const).add continuous_const)).pow 2)
  have bound := average_sq hf hcont (fun t ht => by
    rw [← mul_pow, ← sq_abs (f t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle t ht) _)
  rw [intervalIntegral.integral_const_mul] at bound
  have he : period * (∫ t in (0 : ℝ)..1, g (t * period + v)^2) = energy g := by
    have hh := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun t => g (t+v)^2) period
    rw [smul_eq_mul, zero_mul, one_mul] at hh
    exact hh.trans (integral_period_shift (f := fun t => g t ^ 2)
      (fun t => by simp only [hp t]) v)
  have ht : 0 ≤ ∫ t in (0 : ℝ)..1, g (t * period + v)^2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have h1 : 1 ≤ period := by unfold period; linarith [Real.two_le_pi]
  have hj := (le_mul_of_one_le_left ht h1).trans_eq he
  apply le_of_sq_le_sq _ (mul_nonneg hc (Real.sqrt_nonneg _))
  rw [sq_abs, mul_pow, Real.sq_sqrt (ht.trans hj)]
  exact bound.trans (mul_le_mul_of_nonneg_left hj (sq_nonneg _))

namespace Background

variable {b : Background} {W T : Set E3} {z : E3}

theorem Ready.continuous_jet (hw : b.Ready W) (hz : z ∈ W) (n : ℕ) :
    Continuous (b.jetOrbit n z) := by
  have act := b.core.extended.action
  have hz' := hw.within hz
  have sub : ∀ u, b.Φ u z ∈ b.region := by
    intro u
    have hh := path_mem hz' (u / period)
    rwa [path, div_mul_cancel₀ _ period_pos.ne'] at hh
  have hu := hw.setting.varU_smooth (fitOrigin b.K z) (fitAxis b.K z)
  have hv := hw.setting.varV_smooth (fitOrigin b.K z) (fitAxis b.K z)
  unfold jetOrbit jets jetNorm
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
    continuous_finsetSum _ fun k _ => Continuous.abs ?_
  exact (contDiffOn_pds hw.setting.isOpen (contDiffOn_pairComp hu hv k) (List.ofFn l)).continuousOn
    |>.comp_continuous (act.continuous_orbit hz'.1) sub

theorem Ready.entry_bound (hw : b.Ready W)
    (hn : ∀ z ∈ W, ∀ x ∈ W, b.prim z x 1 ≠ 0) (ct : IsCompact T) (sub : T ⊆ W)
    {m : ℕ} (i : Fin 3) (l : List (Fin 3)) (hl : l.length + 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ T, ∀ v, b.Φ v z ∈ T →
      |pds l (comp (b.K - CoreZero.fit b.K z) i) (b.Φ v z)| ≤ C * b.M m z := by
  obtain ⟨f, hf, eq⟩ := hw.derivative_row hn i l
  obtain ⟨C, hc, bound⟩ := hf.bound hl ct sub
  refine ⟨C, hc, ?_⟩
  intro z hz v hv
  have hzU := (hw.within (sub hz)).1
  have cont : Continuous (fun t => f (z,b.Φ v z,t)) :=
    continuousOn_univ.mp ((hf.smooth hw (sub hz)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨sub hv, trivial⟩)
  have per : Function.Periodic (b.jetOrbit m z) period :=
    b.core.extended.action.periodic_comp hzU (b.jets m z)
  rw [eq _ (sub hz) (sub hv)]
  refine controlled_average hc cont (hw.continuous_jet (sub hz) m) per v ?_
  intro t ht
  have he := bound z hz _ hv t ht
  rwa [path, ← b.core.extended.action.add z hzU] at he

theorem Ready.derivative_bound (hw : b.Ready W)
    (hn : ∀ z ∈ W, ∀ x ∈ W, b.prim z x 1 ≠ 0) (ct : IsCompact T) (sub : T ⊆ W)
    {m n : ℕ} (hl : n + 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ T, ∀ v, b.Φ v z ∈ T →
      ‖iteratedFDeriv ℝ n (b.K - CoreZero.fit b.K z) (b.Φ v z)‖ ≤ C * b.M m z := by
  let J := (Fin n → Fin 3) × Fin 3
  have ex (j : J) := hw.entry_bound hn ct sub (m := m) j.2 (List.ofFn j.1)
    (by simpa only [List.length_ofFn] using hl)
  choose C pos bound using ex
  refine ⟨3 ^ (n+1) * (∑ j, C j), mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => pos j), ?_⟩
  intro z hz v hv
  have sm : ContDiffOn ℝ ∞ (b.K - CoreZero.fit b.K z) b.U :=
    b.core.extended.action.generator_smooth.sub (contDiff_rot _ _).contDiffOn
  have hp : 0 ≤ b.M m z := Real.sqrt_nonneg _
  rw [mul_assoc]
  refine norm_deriv_le b.fill.equilibrium.isOpen sm (hw.within (sub hv)).1
    (mul_nonneg (Finset.sum_nonneg fun j _ => pos j) hp) ?_
  intro l i
  exact (bound (l,i) z hz v hv).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun j _ => pos j) (Finset.mem_univ _)) hp)

end Background

end QS.CoreZero
