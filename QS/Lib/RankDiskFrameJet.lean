module

public import QS.Defs.PhysicalPressureRows
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Derivatives along the coordinate lines of `ℝ × ℝ`, and the jets of order two
(`BoozerDisk.jet G i j`, `i + j = 2`) of a smooth function as values of its second derivative
at the origin. -/

public section

namespace QS.RankDisk.Frame

open Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative along the first coordinate line. -/
theorem hasDerivAt_line_fst {f : ℝ × ℝ → E} {f' : ℝ × ℝ →L[ℝ] E} {a b : ℝ}
    (hf : HasFDerivAt f f' (a, b)) : HasDerivAt (fun u => f (u, b)) (f' (1, 0)) a :=
  hf.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))

/-- The derivative along the second coordinate line. -/
theorem hasDerivAt_line_snd {f : ℝ × ℝ → E} {f' : ℝ × ℝ →L[ℝ] E} {a b : ℝ}
    (hf : HasFDerivAt f f' (a, b)) : HasDerivAt (fun v => f (a, v)) (f' (0, 1)) b :=
  hf.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))

variable {G : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}

section smooth

variable (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G W)

include hW hG

theorem hasFDerivAt_of_mem {z : ℝ × ℝ} (hz : z ∈ W) : HasFDerivAt G (fderiv ℝ G z) z :=
  ((hG.differentiableOn (by simp) z hz).differentiableAt (hW.mem_nhds hz)).hasFDerivAt

theorem hasFDerivAt_fderiv_of_mem {z : ℝ × ℝ} (hz : z ∈ W) :
    HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) z :=
  (((hG.fderiv_of_isOpen hW (m := ∞) (by simp)).differentiableOn (by simp) z hz).differentiableAt
    (hW.mem_nhds hz)).hasFDerivAt

variable (h0 : (0 : ℝ × ℝ) ∈ W)

include h0

/-- `jet G 2 0 = ∂ₓ²G(0) / 2`. -/
theorem jet_two_zero : BoozerDisk.jet G 2 0 = fderiv ℝ (fderiv ℝ G) 0 (1, 0) (1, 0) / 2 := by
  have hslice : ∀ᶠ u in 𝓝 (0 : ℝ), ((u, (0 : ℝ)) : ℝ × ℝ) ∈ W :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds h0)
  have hev : deriv (fun u => G (u, 0)) =ᶠ[𝓝 0] fun u => fderiv ℝ G (u, 0) (1, 0) := by
    filter_upwards [hslice] with u hu
    exact (hasDerivAt_line_fst (hasFDerivAt_of_mem hW hG hu)).deriv
  have h2 : HasDerivAt (fun u => fderiv ℝ G (u, 0) (1, 0))
      (fderiv ℝ (fderiv ℝ G) 0 (1, 0) (1, 0)) 0 := by
    have := (hasDerivAt_line_fst (hasFDerivAt_fderiv_of_mem hW hG h0)).clm_apply
      (hasDerivAt_const (0 : ℝ) ((1, 0) : ℝ × ℝ))
    simpa [Prod.mk_zero_zero] using this
  simp only [BoozerDisk.jet, iteratedDeriv_eq_iterate]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
  rw [hev.deriv_eq, h2.deriv]
  norm_num

/-- `jet G 0 2 = ∂ᵧ²G(0) / 2`. -/
theorem jet_zero_two : BoozerDisk.jet G 0 2 = fderiv ℝ (fderiv ℝ G) 0 (0, 1) (0, 1) / 2 := by
  have hslice : ∀ᶠ v in 𝓝 (0 : ℝ), (((0 : ℝ), v) : ℝ × ℝ) ∈ W :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW.mem_nhds h0)
  have hev : deriv (fun v => G (0, v)) =ᶠ[𝓝 0] fun v => fderiv ℝ G (0, v) (0, 1) := by
    filter_upwards [hslice] with v hv
    exact (hasDerivAt_line_snd (hasFDerivAt_of_mem hW hG hv)).deriv
  have h2 : HasDerivAt (fun v => fderiv ℝ G (0, v) (0, 1))
      (fderiv ℝ (fderiv ℝ G) 0 (0, 1) (0, 1)) 0 := by
    have := (hasDerivAt_line_snd (hasFDerivAt_fderiv_of_mem hW hG h0)).clm_apply
      (hasDerivAt_const (0 : ℝ) ((0, 1) : ℝ × ℝ))
    simpa [Prod.mk_zero_zero] using this
  simp only [BoozerDisk.jet, iteratedDeriv_eq_iterate]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
  rw [hev.deriv_eq, h2.deriv]
  norm_num

/-- `jet G 1 1 = ∂ₓ∂ᵧG(0)`. -/
theorem jet_one_one : BoozerDisk.jet G 1 1 = fderiv ℝ (fderiv ℝ G) 0 (1, 0) (0, 1) := by
  have hslice : ∀ᶠ u in 𝓝 (0 : ℝ), ((u, (0 : ℝ)) : ℝ × ℝ) ∈ W :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds h0)
  have hev : (fun u => deriv (fun v => G (u, v)) 0) =ᶠ[𝓝 0]
      fun u => fderiv ℝ G (u, 0) (0, 1) := by
    filter_upwards [hslice] with u hu
    exact (hasDerivAt_line_snd (hasFDerivAt_of_mem hW hG hu)).deriv
  have h2 : HasDerivAt (fun u => fderiv ℝ G (u, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ G) 0 (1, 0) (0, 1)) 0 := by
    have := (hasDerivAt_line_fst (hasFDerivAt_fderiv_of_mem hW hG h0)).clm_apply
      (hasDerivAt_const (0 : ℝ) ((0, 1) : ℝ × ℝ))
    simpa [Prod.mk_zero_zero] using this
  simp only [BoozerDisk.jet, iteratedDeriv_one]
  rw [hev.deriv_eq, h2.deriv]
  norm_num

end smooth

end QS.RankDisk.Frame
