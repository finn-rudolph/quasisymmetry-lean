module

public import QS.Defs.DiskTransport
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Elementary facts on the disk rotation `turn`, the tube and the angular mean,
used for `QS.RadialTransport`. -/

namespace QS
namespace DiskRadial

open BoozerDisk Real Set
open scoped ContDiff

public theorem q_turn (t : ℝ) (z : ℝ × ℝ) : q (turn t z) = q z := by
  simp only [q, turn]
  linear_combination (z.1 ^ 2 + z.2 ^ 2) * sin_sq_add_cos_sq t

public theorem ψ_turn (t : ℝ) (z : ℝ × ℝ) : ψ (turn t z) = ψ z := by
  simp only [ψ, q_turn]

public theorem turn_turn (s t : ℝ) (z : ℝ × ℝ) : turn s (turn t z) = turn (s + t) z := by
  simp only [turn, cos_add, sin_add, Prod.mk.injEq]
  constructor <;> ring

public theorem turn_zero (z : ℝ × ℝ) : turn 0 z = z := by
  simp [turn]

public theorem turn_origin (t : ℝ) : turn t 0 = 0 := by
  simp [turn]

public theorem turn_periodic (z : ℝ × ℝ) : Function.Periodic (fun t => turn t z) (2 * π) := by
  intro t
  simp [turn, cos_add_two_pi, sin_add_two_pi]

public theorem ψ_nonneg (z : ℝ × ℝ) : 0 ≤ ψ z := by
  simp only [ψ, q]; positivity

public theorem continuous_ψ : Continuous ψ := by
  unfold ψ q; fun_prop

public theorem contDiff_ψ : ContDiff ℝ ∞ ψ := by
  unfold ψ q; fun_prop

public theorem contDiff_turn : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => turn p.1 p.2) := by
  unfold turn
  have hc : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => cos p.1) := contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => sin p.1) := contDiff_sin.comp contDiff_fst
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2.1) := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2.2) := contDiff_snd.comp contDiff_snd
  exact ((hc.mul h1).sub (hs.mul h2)).prodMk ((hs.mul h1).add (hc.mul h2))

public theorem mem_disk {d : BoozerDisk} {z : ℝ × ℝ} : z ∈ d.disk ↔ ψ z < d.δ := Iff.rfl

public theorem mem_domain {d : BoozerDisk} {y : ℝ × ℝ × ℝ} : y ∈ d.domain ↔ ψ y.2 < d.δ := by
  simp [domain, disk]

public theorem domain_eq (d : BoozerDisk) : d.domain = {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
  ext y; exact mem_domain

public theorem isOpen_tube (δ : ℝ) : IsOpen {y : ℝ × ℝ × ℝ | ψ y.2 < δ} :=
  isOpen_lt (continuous_ψ.comp continuous_snd) continuous_const

public theorem isOpen_disk (d : BoozerDisk) : IsOpen d.disk :=
  isOpen_lt continuous_ψ continuous_const

public theorem isOpen_domain (d : BoozerDisk) : IsOpen d.domain := by
  rw [domain_eq]; exact isOpen_tube _

public theorem hasDerivAt_turn (t : ℝ) (z : ℝ × ℝ) :
    HasDerivAt (fun s => turn s z) (-(turn t z).2, (turn t z).1) t := by
  have h1 : HasDerivAt (fun s => cos s * z.1 - sin s * z.2) (-(sin t * z.1 + cos t * z.2)) t := by
    have := ((hasDerivAt_cos t).mul_const z.1).sub ((hasDerivAt_sin t).mul_const z.2)
    convert this using 1; ring
  have h2 : HasDerivAt (fun s => sin s * z.1 + cos s * z.2) (cos t * z.1 - sin t * z.2) t := by
    have := ((hasDerivAt_sin t).mul_const z.1).add ((hasDerivAt_cos t).mul_const z.2)
    convert this using 1; ring
  exact h1.prodMk h2

/-- A smooth function on the tube is smooth along the rotation integral with a smooth weight. -/
public theorem contDiffOn_rotIntegral {δ : ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f {y | ψ y.2 < δ}) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => ∫ t in a..b, k t * f (y.1, turn t y.2))
      {y | ψ y.2 < δ} := by
  apply ContDiffOn.parametric_intervalIntegral (n := ⊤) (isOpen_tube δ)
  apply ContDiffOn.mul
  · exact (hk.comp contDiff_snd).contDiffOn
  · have hg : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ => (p.1.1, turn p.2 p.1.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_turn.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
    refine hf.comp hg.contDiffOn ?_
    rintro ⟨y, t⟩ ⟨hy, -⟩
    simp only [mem_ofPred_eq, ψ_turn] at hy ⊢
    exact hy

/-! ### One-sided profile derivatives -/

public theorem slope_eq_derivWithin {f : ℝ → ℝ} {δ h : ℝ} (hh : h ∈ Ico 0 δ) :
    slope f h = derivWithin f (Ico 0 δ) h := by
  show derivWithin f (Ici 0) h = _
  rw [← Ici_inter_Iio, derivWithin_inter (Iio_mem_nhds hh.2)]

public theorem differentiableWithinAt_Ici {f : ℝ → ℝ} {δ h : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ico 0 δ)) (hh : h ∈ Ico 0 δ) :
    DifferentiableWithinAt ℝ f (Ici 0) h := by
  have := (hf.differentiableOn (by simp)) h hh
  rwa [← Ici_inter_Iio, differentiableWithinAt_inter (Iio_mem_nhds hh.2)] at this

public theorem contDiffOn_slope {f : ℝ → ℝ} {δ : ℝ} (hf : ContDiffOn ℝ ∞ f (Ico 0 δ)) :
    ContDiffOn ℝ ∞ (slope f) (Ico 0 δ) := by
  have h1 : ContDiffOn ℝ ∞ (derivWithin f (Ico 0 δ)) (Ico 0 δ) :=
    hf.derivWithin (uniqueDiffOn_Ico 0 δ) (by simp)
  exact h1.congr (fun h hh => slope_eq_derivWithin hh)

/-- A profile, smooth on `[0, δ)`, composed with `ψ` is smooth on the tube. -/
public theorem contDiffOn_profile {f : ℝ → ℝ} {δ : ℝ} (hf : ContDiffOn ℝ ∞ f (Ico 0 δ)) :
    ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => f (ψ y.2)) {y | ψ y.2 < δ} := by
  refine hf.comp (contDiff_ψ.comp contDiff_snd).contDiffOn ?_
  intro y hy
  exact ⟨ψ_nonneg _, hy⟩

/-! ### The angular mean -/

/-- The angular mean is invariant under rotation of the base point, for any function. -/
public theorem mean_turn (f : ℝ × ℝ × ℝ → ℝ) (l s : ℝ) (z : ℝ × ℝ) :
    mean f (l, turn s z) = mean f (l, z) := by
  simp only [mean]
  congr 1
  have hper : Function.Periodic (fun t => f (l, turn t z)) (2 * π) := by
    intro t; simp only [(turn_periodic z) t]
  simp only [turn_turn]
  rw [intervalIntegral.integral_comp_add_right (fun t => f (l, turn t z)) s, zero_add,
    add_comm (2 * π) s, hper.intervalIntegral_add_eq s 0, zero_add]

end DiskRadial
end QS
