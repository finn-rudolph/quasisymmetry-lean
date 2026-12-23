module

public import QS.Defs.DiskTransport
import QS.Proofs.DiskRadialBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! Calculus on the tube `ψ < δ`: continuity along circles, the fundamental theorem
of calculus in `l` and in the disk angle, and Fubini for continuous integrands. -/

namespace QS
namespace DiskRadial

open BoozerDisk Real Set MeasureTheory
open scoped ContDiff

/-- Fubini for a continuous function of two real variables. -/
public theorem integral_swap {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (a b c e : ℝ) :
    ∫ x in a..b, ∫ y in c..e, F x y = ∫ y in c..e, ∫ x in a..b, F x y := by
  apply MeasureTheory.intervalIntegral_intervalIntegral_swap
  exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

public theorem continuous_turn_curve (z : ℝ × ℝ) : Continuous (fun t : ℝ => turn t z) :=
  contDiff_turn.continuous.comp (continuous_id.prodMk continuous_const)

/-- A function continuous on the tube, along `(a(p), turn (b(p)) z)` for continuous `a, b`. -/
public theorem continuous_tube_comp {δ : ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f {y | ψ y.2 < δ}) {X : Type*} [TopologicalSpace X]
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) {z : ℝ × ℝ} (hz : ψ z < δ) :
    Continuous (fun x => f (a x, turn (b x) z)) := by
  have hc : Continuous (fun x => ((a x, turn (b x) z) : ℝ × ℝ × ℝ)) :=
    ha.prodMk ((continuous_turn_curve z).comp hb)
  exact hf.comp_continuous hc (fun x => by simp only [mem_ofPred_eq, ψ_turn]; exact hz)

public theorem continuous_circle {δ : ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f {y | ψ y.2 < δ}) (l : ℝ) {z : ℝ × ℝ} (hz : ψ z < δ) :
    Continuous (fun t => f (l, turn t z)) :=
  continuous_tube_comp hf continuous_const continuous_id hz

public theorem continuous_line {δ : ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f {y | ψ y.2 < δ}) {z : ℝ × ℝ} (hz : ψ z < δ) :
    Continuous (fun l => f (l, z)) := by
  have := continuous_tube_comp hf continuous_id continuous_const (b := fun _ : ℝ => (0 : ℝ)) hz
  simpa [turn_zero] using this

public theorem mean_sub {δ : ℝ} {f g : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f {y | ψ y.2 < δ}) (hg : ContinuousOn g {y | ψ y.2 < δ})
    {y : ℝ × ℝ × ℝ} (hy : ψ y.2 < δ) : mean (f - g) y = mean f y - mean g y := by
  simp only [mean, Pi.sub_apply]
  rw [intervalIntegral.integral_sub ((continuous_circle hf y.1 hy).intervalIntegrable _ _)
    ((continuous_circle hg y.1 hy).intervalIntegrable _ _), sub_div]

public theorem integral_circle_eq_mean (f : ℝ × ℝ × ℝ → ℝ) (l : ℝ) (w : ℝ × ℝ) :
    ∫ s in (0 : ℝ)..2 * π, f (l, turn s w) = 2 * π * mean f (l, w) := by
  simp only [mean]
  field_simp

/-- The mean of a mean. -/
public theorem mean_mean (f : ℝ × ℝ × ℝ → ℝ) (l : ℝ) (w : ℝ × ℝ) :
    mean (mean f) (l, w) = mean f (l, w) := by
  show (∫ t in (0 : ℝ)..2 * π, mean f (l, turn t w)) / (2 * π) = mean f (l, w)
  simp_rw [mean_turn f l _ w]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

public theorem differentiableAt_of_tube {δ : ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f {y | ψ y.2 < δ}) {y : ℝ × ℝ × ℝ} (hy : ψ y.2 < δ) :
    DifferentiableAt ℝ f y :=
  (hf.differentiableOn (by simp)).differentiableAt ((isOpen_tube δ).mem_nhds hy)

public theorem along_sub {sp : ℝ → ℝ} {f g : ℝ × ℝ × ℝ → ℝ} {y : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    along sp (f - g) y = along sp f y - along sp g y := by
  simp only [along, R, fderiv_sub hf hg, sub_apply]
  ring

/-- A differentiable function constant in `l` has zero `l`-derivative. -/
public theorem fderiv_l_eq_zero {f : ℝ × ℝ × ℝ → ℝ} {y : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f y) (hc : ∀ l : ℝ, f (l, y.2) = f (y.1, y.2)) :
    fderiv ℝ f y (1, 0, 0) = 0 := by
  have hγ : HasDerivAt (fun l : ℝ => ((l, y.2) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ × ℝ)) y.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have h1 := hf.hasFDerivAt.comp_hasDerivAt y.1 hγ
  have h2 : HasDerivAt (fun l : ℝ => f (l, y.2)) 0 y.1 := by
    simp_rw [hc]; exact hasDerivAt_const _ _
  exact h1.unique h2

public theorem hasDerivAt_l {f : ℝ × ℝ × ℝ → ℝ} {l : ℝ} {w : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (l, w)) :
    HasDerivAt (fun l' => f (l', w)) (fderiv ℝ f (l, w) (1, 0, 0)) l := by
  have hγ : HasDerivAt (fun l' : ℝ => ((l', w) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ × ℝ)) l :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  exact hf.hasFDerivAt.comp_hasDerivAt l hγ

public theorem hasDerivAt_rot {f : ℝ × ℝ × ℝ → ℝ} {l σ : ℝ} {z : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (l, turn σ z)) :
    HasDerivAt (fun s => f (l, turn s z)) (R f (l, turn σ z)) σ := by
  have hγ : HasDerivAt (fun s : ℝ => ((l, turn s z) : ℝ × ℝ × ℝ))
      ((0 : ℝ), (-(turn σ z).2, (turn σ z).1)) σ :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_turn σ z)
  exact hf.hasFDerivAt.comp_hasDerivAt σ hγ

public theorem continuousOn_dl {δ : ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f {y | ψ y.2 < δ}) :
    ContinuousOn (fun y => fderiv ℝ f y (1, 0, 0)) {y | ψ y.2 < δ} :=
  (hf.continuousOn_fderiv_of_isOpen (isOpen_tube δ) (by simp)).clm_apply continuousOn_const

public theorem continuousOn_R {δ : ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f {y | ψ y.2 < δ}) :
    ContinuousOn (R f) {y | ψ y.2 < δ} := by
  have hv : Continuous (fun y : ℝ × ℝ × ℝ => ((0 : ℝ), -y.2.2, y.2.1)) := by fun_prop
  exact (hf.continuousOn_fderiv_of_isOpen (isOpen_tube δ) (by simp)).clm_apply hv.continuousOn

/-- The fundamental theorem of calculus in `l`. -/
public theorem integral_dl {δ : ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f {y | ψ y.2 < δ}) {w : ℝ × ℝ} (hw : ψ w < δ) (a b : ℝ) :
    ∫ l in a..b, fderiv ℝ f (l, w) (1, 0, 0) = f (b, w) - f (a, w) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro l _; exact hasDerivAt_l (differentiableAt_of_tube hf hw)
  · exact ((continuous_line (continuousOn_dl hf) hw).intervalIntegrable _ _)

/-- The fundamental theorem of calculus in the disk angle. -/
public theorem integral_R {δ : ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f {y | ψ y.2 < δ}) {z : ℝ × ℝ} (hz : ψ z < δ) (l a b : ℝ) :
    ∫ σ in a..b, R f (l, turn σ z) = f (l, turn b z) - f (l, turn a z) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro σ _
    exact hasDerivAt_rot (differentiableAt_of_tube hf (by simp only [ψ_turn]; exact hz))
  · exact ((continuous_circle (continuousOn_R hf) l hz).intervalIntegrable _ _)

/-- Over a full turn the angular derivative integrates to zero. -/
public theorem integral_R_full {δ : ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f {y | ψ y.2 < δ}) {z : ℝ × ℝ} (hz : ψ z < δ) (l : ℝ) :
    ∫ σ in (0 : ℝ)..2 * π, R f (l, turn σ z) = 0 := by
  rw [integral_R hf hz l 0 (2 * π)]
  have h := turn_periodic z 0
  simp only [zero_add] at h
  rw [h, sub_self]

end DiskRadial
end QS
