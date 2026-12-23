module

public import QS.Proofs.CoreTraceFlux
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-! Differentiating the Rellich multiplier in Cartesian coordinates.
The Hessian terms in div(mainFlux) cancel by symmetry. -/

public section
noncomputable section
namespace QS.CoreTrace.Radial
open Set CoreVariation
open scoped ContDiff

variable {x y : E3} {f : E3 → ℝ}

theorem d_at (n s : ℝ) : HasDerivAt (d n) (n - 1) s := by
  have h₀ := hasDerivAt_id' (𝕜 := ℝ) s
  have h₁ := ((h₀.const_sub 1).const_mul n).sub_const (1 / 2)
  exact (h₁.neg.sub h₀).congr_deriv (by ring)

theorem c_at (n s : ℝ) : HasDerivAt (c n) (dc n s) s := by
  have h₀ := hasDerivAt_id' (𝕜 := ℝ) s
  have h₁ : HasDerivAt (h n) (-n) s :=
    ((h₀.const_sub 1).const_mul n).congr_deriv (by ring)
  have h₂ := (h₁.const_mul 2).mul (h₁.sub_const (1/2))
  exact (h₂.sub ((h₀.const_mul 2).mul_const (n-1))).congr_deriv (by dsimp [dc]; ring)

theorem pd_coord (x y : E3) (i j : Fin 3) :
    pd i (coord x j) y = if j = i then 1 else 0 := by
  have h : DifferentiableAt ℝ (fun y : E3 => y - x) y :=
    (differentiableAt_id.sub_const x)
  rw [show coord x j = comp (fun y => y - x) j from rfl, pd_comp h]
  have hd : HasFDerivAt (fun z => z - x) (ContinuousLinearMap.id ℝ E3) y :=
    (hasFDerivAt_id y).sub_const x
  rw [hd.fderiv]
  simp [PiLp.single_apply, eq_comm]

theorem pd_radius (x y : E3) (i : Fin 3) : pd i (radius x) y = 2 * coord x i y := by
  have h : HasFDerivAt (fun z => z - x) (ContinuousLinearMap.id ℝ E3) y :=
    (hasFDerivAt_id y).sub_const x
  unfold pd radius
  rw [h.norm_sq.fderiv]
  simp [coord, EuclideanSpace.inner_single_right, two_mul]

theorem radial_deriv {a : ℝ → ℝ} {a' : ℝ} (ha : HasDerivAt a a' (radius x y)) :
    DifferentiableAt ℝ (fun z => a (radius x z)) y ∧
      ∀ i, pd i (fun z => a (radius x z)) y = 2 * a' * coord x i y := by
  have h := ha.comp_hasFDerivAt y ((radius_smooth x).differentiable (by simp) y).hasFDerivAt
  refine ⟨h.differentiableAt, fun i => ?_⟩
  change fderiv ℝ (a ∘ radius x) y (EuclideanSpace.single i 1) = _
  rw [h.fderiv, smul_apply, smul_eq_mul, ← pd, pd_radius]
  ring

theorem pd_euler (x y : E3) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    pd i (euler x f) y = pd i f y + ∑ j, coord x j y * pd i (pd j f) y := by
  have h1 := fun j => (smooth_coord x j).differentiable (by simp) y
  have h2 := fun j => (smooth_pd hf j).differentiable (by simp) y
  unfold euler
  rw [pd_sum _ (fun j z => coord x j z * pd j f z) (fun j _ => (h1 j).mul (h2 j))]
  simp only [pd_mul (h1 _) (h2 _), pd_coord, Finset.sum_add_distrib]
  simp

theorem pd_grad (y : E3) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    pd i (gradSq f) y = ∑ j, 2 * pd j f y * pd i (pd j f) y := by
  have h := fun j => (smooth_pd hf j).differentiable (by simp) y
  unfold gradSq
  simp only [sq]
  rw [pd_sum _ (fun j z => pd j f z * pd j f z) (fun j _ => (h j).mul (h j))]
  exact Finset.sum_congr rfl fun j _ => by rw [pd_mul (h j) (h j)]; ring

theorem pd_shift (x y : E3) (n : ℕ) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    pd i (shift x n f) y = pd i f y + (∑ j, coord x j y * pd i (pd j f) y) +
      (2 * (n - 1 : ℝ) * coord x i y * f y + d n (radius x y) * pd i f y) := by
  obtain ⟨hd,hd'⟩ := radial_deriv (x := x) (y := y) (d_at n _)
  have df := hf.differentiable (by simp) y
  unfold shift
  rw [pd_add ((smooth_euler x hf).differentiable (by simp) y) (hd.fun_mul df), pd_mul hd df, hd',
    pd_euler x y hf]

theorem pd_main (x y : E3) (n : ℕ) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    pd i (mainFlux x n f i) y =
      2 * pd i (shift x n f) y * pd i f y + 2 * shift x n f y * pd i (pd i f) y -
        (gradSq f y + coord x i y * pd i (gradSq f) y) := by
  have ds := (smooth_shift x n hf).differentiable (by simp) y
  have dc := (smooth_coord x i).differentiable (by simp) y
  have dp := (smooth_pd hf i).differentiable (by simp) y
  have dg := (smooth_grad hf).differentiable (by simp) y
  unfold mainFlux
  rw [pd_sub ((ds.const_mul 2).fun_mul dp) (dc.fun_mul dg), pd_mul (ds.const_mul 2) dp, pd_mul dc dg,
    pd_const_mul ds, pd_coord]
  simp

theorem pd_end (x y : E3) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    pd i (endFlux x f i) y = f y ^ 2 + 2 * coord x i y * pd i f y * f y := by
  have df := hf.differentiable (by simp) y
  unfold endFlux
  rw [pd_mul ((smooth_coord x i).differentiable (by simp) y) (df.fun_mul df), pd_mul df df, pd_coord]
  simp only [↓reduceIte]
  ring

theorem cancel_hessian (x y : E3) (hf : ContDiff ℝ ∞ f) :
    (∑ i, coord x i y * pd i (gradSq f) y) =
      ∑ i, 2 * (∑ j, coord x j y * pd i (pd j f) y) * pd i f y := by
  simp only [pd_grad y hf, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [pd_comm hf.contDiffAt j i]; ring

theorem div_main (x y : E3) (n : ℕ) (hf : ContDiff ℝ ∞ f) :
    (∑ i, pd i (mainFlux x n f i) y) =
      2 * shift x n f y * lap f y + (2 * d n (radius x y) - 1) * gradSq f y +
        4 * (n - 1 : ℝ) * euler x f y * f y := by
  simp only [pd_main x y n hf, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    cancel_hessian x y hf, pd_shift x y n hf]
  simp only [Fin.sum_univ_three, gradSq, euler, lap]
  ring

theorem div_end (x y : E3) (hf : ContDiff ℝ ∞ f) :
    (∑ i, pd i (endFlux x f i) y) = 3 * f y ^ 2 + 2 * euler x f y * f y := by
  simp only [pd_end x y hf, euler, Fin.sum_univ_three]
  ring

theorem radius_coords (x y : E3) : radius x y = ∑ i, coord x i y ^ 2 := by
  rw [radius, norm_sq_eq_sum3, Fin.sum_univ_three]
  rfl

theorem dot_main (x y : E3) (n : ℕ) (f : E3 → ℝ) :
    (∑ i, coord x i y * mainFlux x n f i y) =
      2 * shift x n f y * euler x f y - radius x y * gradSq f y := by
  simp only [mainFlux, euler, radius_coords, Fin.sum_univ_three]
  ring

theorem dot_end (x y : E3) (f : E3 → ℝ) :
    (∑ i, coord x i y * endFlux x f i y) = radius x y * f y ^ 2 := by
  simp only [endFlux, radius_coords, Fin.sum_univ_three]
  ring

end QS.CoreTrace.Radial
end
