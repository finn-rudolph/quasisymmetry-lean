module

public import QS.Proofs.CoreZeroMinorant
public import QS.Proofs.CoreZeroCoords
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthLeaves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary trace estimates for a symmetric Hessian in three dimensions. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


def unit3 (j : Fin 3) : E3 := EuclideanSpace.single j 1
def traceD (f : E3 → ℝ) (x : E3) := divergence (gradient f) x

theorem unit3_norm (j : Fin 3) : ‖unit3 j‖ = 1 := by simp [unit3]

variable {x : E3} {f : E3 → ℝ} {U : Set E3} {σ r : ℝ}

theorem traceD_sum (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    traceD f x = hess f x (unit3 0) (unit3 0) + hess f x (unit3 1) (unit3 1) +
      hess f x (unit3 2) (unit3 2) := by
  have h (j : Fin 3) : partialDeriv (gradient f) x j j = hess f x (unit3 j) (unit3 j) := by
    rw [partialDeriv_eq_fderiv_component (dif op (contDiffOn_gradient hf op) hx)]
    simp only [gradient_apply,der_slot (hf.contDiffAt (op.mem_nhds hx)),unit3]
  rw [traceD,divergence_eq_sum3,h,h,h]

theorem hess_abs (f : E3 → ℝ) (x w : E3) :
    |hess f x w w| ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖w‖^2 := by
  let H := fderiv ℝ (fderiv ℝ f) x
  rw [← Real.norm_eq_abs,pow_two,← mul_assoc]
  exact ((H w).le_opNorm w).trans (mul_le_mul_of_nonneg_right (H.le_opNorm w) (norm_nonneg _))

theorem traceD_le (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    |traceD f x| ≤ 3 * ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have h (j) := abs_le.mp (hess_abs f x (unit3 j))
  simp only [unit3_norm,one_pow,mul_one] at h
  rw [traceD_sum op hf hx]
  exact abs_le.mpr ⟨by linarith [h 0,h 1,h 2],by linarith [h 0,h 1,h 2]⟩

theorem diag_est (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U)
    (hs : |σ| = 1) (low : ∀ w, -r * ‖w‖^2 ≤ σ * hess f x w w) (j : Fin 3) :
    σ * hess f x (unit3 j) (unit3 j) ≤ |traceD f x| + 2*r := by
  have h (k) := low (unit3 k)
  simp only [unit3_norm,one_pow,mul_one] at h
  have e := le_abs_self (σ * traceD f x)
  rw [abs_mul,hs,one_mul] at e
  conv_lhs at e => rw [traceD_sum op hf hx]
  have hj : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hj j with e' | e' | e' <;> rw [e'] <;> linarith [h 0,h 1,h 2]

theorem hess_est (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U)
    (hs : |σ| = 1) (hr : 0 ≤ r) (low : ∀ w, -r * ‖w‖^2 ≤ σ * hess f x w w) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 9 * (|traceD f x| + 4*r) := by
  have diag := diag_est op hf hx hs low
  have two (w : E3) (hw : ‖w‖ ≤ 2) : -4*r ≤ σ * hess f x w w := by
    apply le_trans _ (low w)
    have le := pow_le_pow_left₀ (norm_nonneg _) hw 2
    linarith [mul_le_mul_of_nonneg_left le hr]
  have e (j k) : |hess f x (unit3 j) (unit3 k)| ≤ |traceD f x| + 4*r := by
    have hp := two (unit3 j + unit3 k) (by
      apply (norm_add_le _ _).trans; rw [unit3_norm,unit3_norm]; norm_num)
    have hm := two (unit3 j - unit3 k) (by
      apply (norm_sub_le _ _).trans; rw [unit3_norm,unit3_norm]; norm_num)
    have he : hess f x (unit3 k) (unit3 j) = hess f x (unit3 j) (unit3 k) :=
      (hf.contDiffAt (op.mem_nhds hx)).isSymmSndFDerivAt (by simp) _ _
    have dj := diag j
    have dk := diag k
    rw [← one_mul |hess f x (unit3 j) (unit3 k)|,← hs,← abs_mul]
    unfold hess at *
    simp only [map_add,add_apply,map_sub,sub_apply,he] at hp hm
    exact abs_le.mpr ⟨by linarith only [hp,dj,dk],by linarith only [hm,dj,dk]⟩
  have p (j) : ‖fderiv ℝ (fderiv ℝ f) x (unit3 j)‖ ≤ 3 * (|traceD f x| + 4*r) := by
    apply norm_linear_le (by positivity)
    exact fun k => by rw [Real.norm_eq_abs]; exact e j k
  exact (norm_linear_le (by positivity) p).trans_eq (by ring)

end

end QS.CoreZero.Background
