module

public import QS.Lib.RankGaugeInput
import QS.Proofs.DefiniteDiskEquilibrium
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The derivative formulas for a nonzero dilation and field factor also
apply to negative factors. Use the same sign in both. -/

public section

namespace QS.RankDisk.Gauge

open RankOne DefiniteDisk
open scoped ContDiff

theorem scale_nonzero {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {m e : ℝ}
    (hm : m ≠ 0) (he : e ≠ 0) (h : IsEquilibrium U B p) :
    IsEquilibrium (DiskScale.dilate ⟨m, e⟩ '' U) (DiskScale.field ⟨m, e⟩ B)
      (DiskScale.pressure ⟨m, e⟩ p) where
  isOpen := by
    rw [dilate_image_eq U he]
    exact h.isOpen.preimage
      (continuous_const_smul (e⁻¹ : ℝ) : Continuous fun y : E3 => e⁻¹ • y)
  field_smooth := by
    rw [field_eq]
    exact ContDiffOn.const_smul m⁻¹ (h.field_smooth.comp
      (contDiff_const_smul (e⁻¹ : ℝ) : ContDiff ℝ ∞ fun y : E3 => e⁻¹ • y).contDiffOn
      (fun y hy => (mem_dilate_iff he y).1 hy))
  pressure_smooth := by
    rw [pressure_eq]
    exact ContDiffOn.const_smul ((m ^ 2)⁻¹ : ℝ) (h.pressure_smooth.comp
      (contDiff_const_smul (e⁻¹ : ℝ) : ContDiff ℝ ∞ fun y : E3 => e⁻¹ • y).contDiffOn
      (fun y hy => (mem_dilate_iff he y).1 hy))
  nonzero y hy := smul_ne_zero (inv_ne_zero hm) (h.nonzero _ ((mem_dilate_iff he y).1 hy))
  solenoidal y hy := by
    rw [divergence_scale B he, h.solenoidal _ ((mem_dilate_iff he y).1 hy), mul_zero]
  balance y hy := by
    rw [curl_scale B he, gradient_scale p he, ← h.balance _ ((mem_dilate_iff he y).1 hy)]
    show cross _ (m⁻¹ • B (e⁻¹ • y)) = _
    rw [cross_smul_left, cross_smul_right, smul_smul]
    congr 1
    ring

variable (i : Input) {d : ℝ}

theorem Input.scale (hd : 0 < d) :
    IsEquilibrium (spatial ⟨i.b,d⟩ i.ε '' i.U) (field ⟨i.b,d⟩ i.ε i.B)
      (pressure ⟨i.b,d⟩ i.ε i.p) := by
  have h := scale_nonzero (mul_ne_zero i.ep i.bp.ne') (mul_ne_zero i.ep hd.ne') i.eqm
  have hS : spatial ⟨i.b,d⟩ i.ε = DiskScale.dilate ⟨i.ε*i.b,i.ε*d⟩ := by
    funext x; simp [spatial,DiskScale.dilate,smul_smul]
  have hi : i.ε⁻¹ = i.ε := inv_eq_of_mul_eq_one_right i.e2
  have hB : field ⟨i.b,d⟩ i.ε i.B = DiskScale.field ⟨i.ε*i.b,i.ε*d⟩ i.B := by
    funext x
    simp [field,DiskScale.field,DiskScale.original,smul_smul,hi,mul_comm]
  have hp : pressure ⟨i.b,d⟩ i.ε i.p = DiskScale.pressure ⟨i.ε*i.b,i.ε*d⟩ i.p := by
    funext x
    simp [pressure,DiskScale.pressure,DiskScale.original,smul_smul,hi,mul_pow,
      show i.ε^2 = 1 by rw [sq,i.e2], mul_comm]
  rw [hS,hB,hp]
  exact h

theorem Input.original (hd : 0 < d) (x : E3) :
    RankOne.original ⟨i.b,d⟩ i.ε (spatial ⟨i.b,d⟩ i.ε x) = x := by
  change d⁻¹ • (i.ε • (i.ε • (d • x))) = x
  rw [smul_smul i.ε i.ε,i.e2,one_smul,inv_smul_smul₀ hd.ne']

theorem Input.field (hd : 0 < d) (x : E3) :
    RankOne.field ⟨i.b,d⟩ i.ε i.B (spatial ⟨i.b,d⟩ i.ε x) = (i.ε / i.b) • i.B x := by
  change i.ε • i.b⁻¹ • i.B (RankOne.original ⟨i.b,d⟩ i.ε (spatial ⟨i.b,d⟩ i.ε x)) = _
  rw [i.original hd, smul_smul,div_eq_mul_inv]

theorem Input.pressure (hd : 0 < d) (x : E3) :
    RankOne.pressure ⟨i.b,d⟩ i.ε i.p (spatial ⟨i.b,d⟩ i.ε x) = i.p x / i.b^2 := by
  change i.p (RankOne.original ⟨i.b,d⟩ i.ε (spatial ⟨i.b,d⟩ i.ε x)) / i.b^2 = _
  rw [i.original hd]

theorem Input.abs_sign : |i.ε| = 1 := by rcases i.sig.sign with h|h <;> rw [h] <;> norm_num

end QS.RankDisk.Gauge
