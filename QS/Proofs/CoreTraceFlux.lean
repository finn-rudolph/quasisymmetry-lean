module

public import QS.Proofs.CoreTraceRemove
public import QS.Proofs.CoreTraceSquares
public import QS.Proofs.CoreVariationCommute
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The vector multiplier and its behavior at the pole. Write
s = |y-x|² and W = (exp s / s)^n. The two terms of the flux are
W times a Rellich multiplier and W c/s times a radial multiple of f². -/

public section
noncomputable section
namespace QS.CoreTrace.Radial
open Set Filter Topology CoreVariation
open scoped ContDiff

@[expose] def coord (x : E3) (i : Fin 3) (y : E3) := (y - x) i
@[expose] def euler (x : E3) (f : E3 → ℝ) (y : E3) := ∑ i, coord x i y * pd i f y
@[expose] def gradSq (f : E3 → ℝ) (y : E3) := ∑ i, pd i f y ^ 2
@[expose] def weight (n : ℕ) (s : ℝ) := (Real.exp s / s) ^ n
@[expose] def lower (n : ℕ) (s : ℝ) := weight n s * c n s / s
@[expose] def shift (x : E3) (n : ℕ) (f : E3 → ℝ) (y : E3) :=
  euler x f y + d n (radius x y) * f y
@[expose] def mainFlux (x : E3) (n : ℕ) (f : E3 → ℝ) (i : Fin 3) (y : E3) :=
  2 * shift x n f y * pd i f y - coord x i y * gradSq f y
@[expose] def endFlux (x : E3) (f : E3 → ℝ) (i : Fin 3) (y : E3) :=
  coord x i y * (f y * f y)
@[expose] def flux (x : E3) (n : ℕ) (f : E3 → ℝ) (i : Fin 3) (y : E3) :=
  weight n (radius x y) * mainFlux x n f i y + lower n (radius x y) * endFlux x f i y

variable {x y : E3} {f g : E3 → ℝ}

theorem smooth_coord (x : E3) (i : Fin 3) : ContDiff ℝ ∞ (coord x i) :=
  contDiff_euclidean.mp (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ (fun y : E3 => y - x)) i

theorem smooth_pd (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (pd i f) :=
  contDiffOn_univ.mp (contDiffOn_pd isOpen_univ hf.contDiffOn i)

theorem smooth_lap (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  contDiffOn_univ.mp (contDiffOn_lap isOpen_univ hf.contDiffOn)

theorem smooth_euler (x : E3) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (euler x f) :=
  ContDiff.sum fun i _ => (smooth_coord x i).mul (smooth_pd hf i)

theorem smooth_grad (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradSq f) :=
  ContDiff.sum fun i _ => (smooth_pd hf i).pow 2

theorem smooth_shift (x : E3) (n : ℕ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (shift x n f) := by
  have hs := radius_smooth x
  exact (smooth_euler x hf).add
    ((((contDiff_const.mul (contDiff_const.sub hs)).sub contDiff_const).neg.sub hs).mul hf)

theorem smooth_main (x : E3) (n : ℕ) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (mainFlux x n f i) :=
  ((contDiff_const.mul (smooth_shift x n hf)).mul (smooth_pd hf i)).sub
    ((smooth_coord x i).mul (smooth_grad hf))

theorem smooth_end (x : E3) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (endFlux x f i) :=
  (smooth_coord x i).mul (hf.mul hf)

theorem flat_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hz : IsFlatAt g x) :
    IsFlatAt (fun y => f y * g y) x :=
  hz.bilinear_right (ContinuousLinearMap.mul ℝ ℝ) isOpen_univ (mem_univ x)
    hf.contDiffOn hg.contDiffOn

theorem flat_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hz : IsFlatAt f x) (hw : IsFlatAt g x) : IsFlatAt (fun y => f y + g y) x := by
  have h := flat_mul (contDiff_const (c := (-1 : ℝ))) hg hw
  simpa only [neg_one_mul, sub_neg_eq_add] using
    hz.sub hf.contDiffAt (contDiff_const.mul hg).contDiffAt h

theorem flat_grad (hf : ContDiff ℝ ∞ f) (hz : IsFlatAt f x) : IsFlatAt (gradSq f) x := by
  have h := fun i => flat_mul (smooth_pd hf i) (smooth_pd hf i)
    (hz.pd isOpen_univ (mem_univ x) hf.contDiffOn i)
  have s := fun i => (smooth_pd hf i).mul (smooth_pd hf i)
  unfold gradSq
  simp only [Fin.sum_univ_three, sq]
  exact flat_add ((s 0).add (s 1)) (s 2) (flat_add (s 0) (s 1) (h 0) (h 1)) (h 2)

theorem flat_main (n : ℕ) (hf : ContDiff ℝ ∞ f) (hz : IsFlatAt f x) (i : Fin 3) :
    IsFlatAt (mainFlux x n f i) x := by
  have hs := contDiff_const (c := (2 : ℝ)) |>.mul (smooth_shift x n hf)
  exact (flat_mul hs (smooth_pd hf i) (hz.pd isOpen_univ (mem_univ x) hf.contDiffOn i)).sub
    (hs.mul (smooth_pd hf i)).contDiffAt ((smooth_coord x i).mul (smooth_grad hf)).contDiffAt
      (flat_mul (smooth_coord x i) (smooth_grad hf) (flat_grad hf hz))

/-- The actual flux is C¹ at the pole, with no inner cutoff. -/
theorem flux_C1 (n : ℕ) (hf : ContDiff ℝ ∞ f) (hz : IsFlatAt f x) (i : Fin 3) :
    ContDiff ℝ 1 (flux x n f i) := by
  have hs : ContDiff ℝ 1 (radius x) := (radius_smooth x).of_le (by simp)
  have he := hs.exp.pow n
  have hh : ContDiff ℝ 1 (fun y => h n (radius x y)) :=
    contDiff_const.mul (contDiff_const.sub hs)
  have hc : ContDiff ℝ 1 (fun y => c n (radius x y)) :=
    ((contDiff_const.mul hh).mul (hh.sub contDiff_const)).sub
      ((contDiff_const.mul hs).mul contDiff_const)
  have ht : IsFlatAt (endFlux x f i) x :=
    flat_mul (smooth_coord x i) (hf.mul hf) (flat_mul hf hf hz)
  have h1 := he.mul (flat_quotient (smooth_main x n hf i) (flat_main n hf hz i) n)
  have h2 := (he.mul hc).mul (flat_quotient (smooth_end x hf i) ht (n + 1))
  have hall := h1.add h2
  convert hall using 1
  funext y
  simp only [flux, lower, weight, pow_succ, div_eq_mul_inv, mul_inv_rev]
  ring

end QS.CoreTrace.Radial
end
