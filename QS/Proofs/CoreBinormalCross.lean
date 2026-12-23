module

public import QS.Proofs.CoreBinormalUniform
public import QS.Proofs.CoreBinormalSlots
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationSecond
import QS.Proofs.ZeroMomentBracketCross
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The differentiated determinant identity resolves the binormal derivative without introducing a
normalized frame. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {W : Set E3} {B K X Y Z : E3 → E3} {p : E3 → ℝ}

theorem order_inner (hZ : ContDiffOn ℝ ∞ Z W)
    (h : ∀ i, IsLinOrder W 0 X Y (comp B i)) :
    IsLinOrder W 0 X Y (fun y => inner ℝ (Z y) (B y)) := by
  have hh := IsLinOrder.sum Finset.univ (fun i y => comp Z i y * comp B i y)
    (fun i _ => (h i).mul_left (contDiffOn_comp hZ i))
  exact hh.congr fun y _ => (inner_sum _ _).symm

theorem div_order (hS : Setting W B K p) (o e : E3) :
    IsLinOrder W 0 (varU B K o e) (varV B o e) (divergence (varU B K o e)) := by
  let X := varU B K o e
  let Y := varV B o e
  have hDB := hS.field_smooth.fderiv_of_isOpen hS.isOpen (m := ∞) (by simp)
  have h1 : IsLinOrder W 0 X Y (fun y => inner ℝ (K y) (Y y)) :=
    order_inner hS.generator_smooth IsLinOrder.compY
  have h2 : IsLinOrder W 0 X Y (fun y => inner ℝ (K y) (fderiv ℝ B y (X y))) := by
    refine order_inner hS.generator_smooth fun i => ?_
    have hh := IsLinOrder.sum (X := X) (Y := Y) Finset.univ
      (fun j y => fderiv ℝ B y (unitVec j) i * comp X j y)
      (fun j _ => (IsLinOrder.compX j).mul_left (contDiffOn_comp
        (hDB.clm_apply (contDiffOn_const (c := unitVec j))) i))
    refine hh.congr fun y _ => ?_
    change _ = fderiv ℝ B y (X y) i
    rw [mat_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h3 : IsLinOrder W 0 X Y (fun y => inner ℝ (fderiv ℝ B y (K y)) (X y)) :=
    order_inner (hDB.clm_apply hS.generator_smooth) IsLinOrder.compX
  have hi : ContDiffOn ℝ ∞ (fun y => (angularPairing B K y)⁻¹) W :=
    (hS.field_smooth.inner ℝ hS.generator_smooth).inv hS.pairing_ne
  refine (((h1.add h2).sub h3).mul_left hi).congr fun y hy => ?_
  apply mul_left_cancel₀ (hS.pairing_ne y hy)
  dsimp only
  rw [← mul_assoc, mul_inv_cancel₀ (hS.pairing_ne y hy), one_mul, hS.pairing_mul_divergence_varU o e hy,
    fderiv_pairing_apply (hS.dB hy) (hS.dK hy), lieMagneticForm]
  rw [real_inner_comm (fderiv ℝ B y (X y)) (K y)]
  unfold X Y
  ring

/-- The unnormalized binormal vector. -/
@[expose] noncomputable def rawL (B : E3 → E3) (p : E3 → ℝ) (y : E3) : E3 :=
  cross (B y) (gradient (totalPressure B p) y)

theorem rawL_smooth (hS : Setting W B K p) : ContDiffOn ℝ ∞ (rawL B p) W :=
  contDiffOn_cross hS.field_smooth hS.c_smooth

theorem rawL_core {o e x : E3} {c r : ℝ} {Γ : Set E3} {Ψ : E3 → ℝ}
    (fr : IsKernelFrame B K p Ψ o e r c x) (hΓ : IsAxisCircle Γ o e r) (hx : x ∈ Γ) :
    rawL B p x = (c * (c ^ 2 * r ^ 2)) • e := by
  rw [hΓ.2.2] at hx
  have hx' : inner ℝ (x - o) e = 0 ∧ ‖x - o‖ = r := hx
  rw [rawL, fr.field_eq, fr.gradient_total, rotationField, cross_smul_left,
    cross_smul_right, cross_cross_eq_left, ← neg_sub x o, inner_neg_right,
    real_inner_comm (x - o) e, hx'.1, neg_zero, zero_smul, inner_neg_right,
    real_inner_self_eq_norm_sq, hx'.2, zero_sub, neg_smul, neg_neg, smul_smul, smul_smul, mul_assoc]

/-- `L·∇Uₖ` plus a first derivative of u has order zero. -/
theorem cross_order (hS : Setting W B K p) (o e : E3) (k : Fin 3) :
    IsLinOrder W 0 (varU B K o e) (varV B o e)
      (fun y => dirB (rawL B p) (comp (varU B K o e) k) y +
        dirB (fun z => cross (unitVec k) (B z)) (varu B K p o e) y) := by
  let X := varU B K o e
  let Y := varV B o e
  let C := gradient (totalPressure B p)
  let a := unitVec k
  have h1 := (div_order hS o e).mul_left (contDiffOn_comp (rawL_smooth hS) k)
  have h2 : IsLinOrder W 0 X Y (fun y => inner ℝ
      (fderiv ℝ C y (cross a (B y))) (X y)) :=
    order_inner ((hS.c_smooth.fderiv_of_isOpen hS.isOpen (by simp)).clm_apply
      (contDiffOn_cross contDiffOn_const hS.field_smooth)) IsLinOrder.compX
  have h3 : IsLinOrder W 0 X Y (fun y => inner ℝ
      (fderiv ℝ B y (cross (C y) a)) (X y)) :=
    order_inner ((hS.field_smooth.fderiv_of_isOpen hS.isOpen (by simp)).clm_apply
      (contDiffOn_cross hS.c_smooth contDiffOn_const)) IsLinOrder.compX
  refine ((h1.add h2).add h3).congr fun y hy => ?_
  have hX : DifferentiableAt ℝ X y := hS.dvarU o e hy
  have hu : varu B K p o e = (fun z => inner ℝ (C z) (X z)) :=
    funext fun z => by rw [varu, fderiv_eq_inner_gradient]
  have hz : (fun z => inner ℝ (B z) (X z)) =ᶠ[𝓝 y] fun _ => 0 :=
    eventually_of_mem (hS.isOpen.mem_nhds hy) fun z hz => hS.inner_field_varU o e hz
  have hh := congrArg (fun D : E3 →L[ℝ] ℝ => D (cross (C y) a)) hz.fderiv_eq
  simp only [fderiv_inner_apply ℝ (hS.dB hy) hX, fderiv_const_apply, zero_apply] at hh
  have ht := QS.ZeroMoment.inner_cross_trace (fderiv ℝ X y) (B y) (C y) (unitVec k)
  rw [QS.ZeroMoment.trace_eq_divergence, inner_unitVec, inner_unitVec,
    real_inner_comm (C y) (fderiv ℝ X y (cross (unitVec k) (B y)))] at ht
  rw [← fderiv_eq_dirB, ← fderiv_eq_dirB, hu,
    fderiv_inner_apply ℝ (hS.dc hy) hX]
  change cross (B y) (C y) k * divergence X y +
    inner ℝ (fderiv ℝ C y (cross (unitVec k) (B y))) (X y) +
    inner ℝ (fderiv ℝ B y (cross (C y) (unitVec k))) (X y) =
    fderiv ℝ (fun z => X z k) y (cross (B y) (C y)) +
    (inner ℝ (C y) (fderiv ℝ X y (cross (unitVec k) (B y))) +
      inner ℝ (fderiv ℝ C y (cross (unitVec k) (B y))) (X y))
  rw [fderiv_component hX k]
  unfold a at hh
  linarith

end QS.CoreBinormal
