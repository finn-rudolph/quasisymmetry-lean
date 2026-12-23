module

public import QS.Proofs.FlatFrontierRowMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Eliminate the six homogeneous unknowns. The correction always has the
factor t / b, t = λ⁻¹. We retain the exact multipliers of the seven errors. -/

@[expose] public section

namespace QS.FrontierRows

open FlatCollar FrontierStrip Set Matrix

noncomputable section

def fac (z : Param) : ℂ := z.1 * z.2.2
def scale (z : Param) : ℂ := z.1 ^ 6 * (z.2.2 : ℂ) ^ 8
def scaleRow (i : Fin 7) (z : Param) : ℂ := scale z * z.1 ^ deg i
def mix (i : Fin 6) (z : Param) : ℂ :=
  z.1 ^ (deg i.castSucc + 1 - 2*i.val) * (z.2.2 : ℂ) ^ (5 - i.val)

def Model.corr (W : Model) (z : Param × Plane) : RowV :=
  W.rem 6 z - ∑ i : Fin 6, (W.weights (z.1.1,z.2) i * mix i z.1) • W.b i.castSucc z

def Model.elim (W : Model) (z : Param × Plane) : RowV :=
  W.lead 6 (z.1.2,z.2) + fac z.1 • W.corr z

end

theorem freq_mu (r : ℝ) {n : ℤ} (hn : n ≠ 0) :
    (freq n ^ 2 * (direction r).2) * modeMu r n = 1 := by
  have ha := Complex.ofReal_ne_zero.mpr (slopeNorm_pos r).ne'
  have hb := root_ne hn
  rw [modeMu, ← sq_root]
  simp only [direction,freq,Complex.ofReal_div,Complex.ofReal_one]
  field_simp

theorem mix_pow (i : Fin 6) (z : Param) :
    scaleRow i.castSucc z = fac z * mix i z * (z.1 ^ 2 * z.2.2) ^ (i.val+2) := by
  unfold scaleRow scale fac mix deg
  fin_cases i <;> norm_num <;> ring

theorem mix_mul (i : Fin 6) (r : ℝ) {n : ℤ} (hn : n ≠ 0) :
    scaleRow i.castSucc (param r n) * modeMu r n ^ (i.val+2) =
      fac (param r n) * mix i (param r n) := by
  rw [mix_pow,mul_assoc,← mul_pow]
  simp only [param,freq_mu r hn,one_pow,mul_one]

theorem top_mul (r : ℝ) {n : ℤ} (hn : n ≠ 0) :
    scaleRow 6 (param r n) * modeMu r n ^ 8 = 1 := by
  have he (z : Param) : scaleRow 6 z = (z.1 ^ 2 * z.2.2) ^ 8 := by
    norm_num [scaleRow,scale,deg]
    ring
  rw [he,← mul_pow]
  simp only [param,freq_mu r hn,one_pow]

theorem scale_mul (i : Fin 7) (r : ℝ) {n : ℤ} (hn : n ≠ 0) :
    scaleRow i (param r n) * modeRoot n ^ deg i = scale (param r n) := by
  rw [scaleRow,mul_assoc,← mul_pow]
  simp only [param,freq,inv_mul_cancel₀ (root_ne hn),one_pow,mul_one]

variable (W : Model) (d : FlatCollar) (G : E3 → E3) (r : ℝ) {n : ℤ} (hn : n ≠ 0)
  (y : Plane)

include hn

theorem Model.scale_res (i : Fin 7) :
    scaleRow i (param r n) * W.res d G i r n y =
      scale (param r n) * (W.a i (freq n,y) ⬝ᵥ d.obsU G n y) +
      (scaleRow i (param r n) * modeMu r n ^ (i.val+2)) *
        (W.b i (param r n,y) ⬝ᵥ d.obsV G r n y) := by
  simp only [Model.res,Model.rows,smul_dotProduct,smul_eq_mul,mul_add,← mul_assoc,scale_mul i r hn]

theorem Model.elim_eq (he : (W.corner (freq n,y)).det ≠ 0) :
    W.elim (param r n,y) ⬝ᵥ d.obsV G r n y =
      scaleRow 6 (param r n) * W.res d G 6 r n y -
        ∑ i : Fin 6, W.weights (freq n,y) i *
          (scaleRow i.castSucc (param r n) * W.res d G i.castSucc r n y) := by
  have htop := W.scale_res d G r hn y 6
  rw [show (6 : Fin 7).val+2 = 8 by decide, top_mul r hn,one_mul] at htop
  have hrest (i : Fin 6) := W.scale_res d G r hn y i.castSucc
  simp only [Fin.val_castSucc,mix_mul _ _ hn] at hrest
  rw [htop,← Model.recover he]
  simp_rw [hrest, mul_add]
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  have h :
      ∑ i : Fin 6, W.weights (freq n,y) i * (scale (param r n) *
        (W.a i.castSucc (freq n,y) ⬝ᵥ d.obsU G n y)) =
      ∑ i : Fin 6, scale (param r n) * (W.weights (freq n,y) i *
        (W.a i.castSucc (freq n,y) ⬝ᵥ d.obsU G n y)) := by
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [h,add_sub_add_left_eq_sub]
  have hE (z : Param × Plane) : W.elim z =
      W.b 6 z - fac z.1 • ∑ i : Fin 6,
        (W.weights (z.1.1,z.2) i * mix i z.1) • W.b i.castSucc z := by
    simp only [Model.elim,Model.corr,Model.b,smul_sub,add_sub_assoc,fac]
  rw [hE,sub_dotProduct,smul_dotProduct,sum_dotProduct,smul_eq_mul,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct,smul_eq_mul]
  simp only [param]
  ring

end QS.FrontierRows
