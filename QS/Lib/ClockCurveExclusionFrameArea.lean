module

public import QS.Proofs.DiskRowsSolve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Adding a multiple of k in the L direction before the area pivot
changes the output only by the free monomial. This identity holds
globally in the ring of real coefficient functions even if k has zeros
away from the center. -/

@[expose] public section

namespace QS.ClockCurve.FrameArea

open Pressure RankDisk DiskRows

noncomputable section

def adjust (d : PressureData) (m : ℕ) (X : Triple) : Triple :=
  { X with L := X.L - axial d.k * integralV (degreePart (jacResidual d X) (m-1)) }

private theorem integral_add (P Q : Poly) :
    integralV (P+Q) = integralV P + integralV Q := by
  refine poly_ext fun i j => ?_
  rw [cf_add]
  cases j with
  | zero => rw [cf_integralV_zero,cf_integralV_zero,cf_integralV_zero,add_zero]
  | succ j =>
    rw [cf_integralV_succ,cf_integralV_succ,cf_integralV_succ,cf_add]
    ext l
    simp only [Pi.add_apply]
    ring

private theorem part_twice (P : Poly) (m : ℕ) :
    degreePart (degreePart P m) m = degreePart P m := by
  refine poly_ext fun i j => ?_
  rw [cf_degreePart,cf_degreePart]
  split <;> rfl

private theorem k_mul (k : ℝ → ℝ) (P : Poly) :
    axial k * (axial (fun l => (k l)⁻¹) * (axial k * P)) = axial k * P := by
  have h : k * (fun l => (k l)⁻¹) * k = k := by
    ext l
    exact mul_inv_mul_cancel (k l)
  rw [← mul_assoc, ← mul_assoc, axial, axial, ← map_mul, ← map_mul, h]

theorem shift (d : PressureData) {m : ℕ} (hm : 2 ≤ m) (X : Triple)
    (hx : Close 2 (leading d) X) (P : Poly) :
    adjust d m { X with L := X.L + degreePart (axial d.k * P) m } =
      trial (adjust d m X) m (coeff (axial d.k * P) m 0) := by
  let B := degreePart (axial d.k * P) m
  let Y := { X with L := X.L + B }
  have he : Y.L-X.L = B := add_sub_cancel_left _ _
  have h : Close m X Y := by
    refine ⟨(Close.refl m X).N, ?_, (Close.refl m X).T⟩
    rw [he]
    exact highOrder_degreePart _ _
  have ha := degreePart_zero_of_highOrder (m := m-1)
    ((area_step hm hx h (Close.refl (m+1) X).N (Close.refl (m+1) X).T).of_le (by omega))
  rw [degreePart_sub,degreePart_sub,part_axial_mul,degreePart_dv _ (by omega),
    he, show degreePart B m = B from part_twice _ _, sub_eq_zero, sub_eq_iff_eq_add] at ha
  have hb : axial d.k * (axial (fun l => (d.k l)⁻¹) * integralV (dv B)) = integralV (dv B) := by
    unfold B
    rw [part_axial_mul,dv_mul,dv_axial,zero_mul,zero_add,int_axial_mul,k_mul]
  have ht : B - integralV (dv B) = axial (coeff (axial d.k * P) m 0) * u ^ m :=
    degreePart_sub_integralV (by omega) _
  suffices hy : Y.L - axial d.k * integralV (degreePart (jacResidual d Y) (m-1)) =
      X.L - axial d.k * integralV (degreePart (jacResidual d X) (m-1)) +
        axial (coeff (axial d.k * P) m 0) * u^m from
    congrArg (fun l => (⟨X.N,l,X.T⟩ : Triple)) hy
  rw [ha,integral_add,int_axial_mul,mul_add,hb]
  linear_combination he + ht

end

end QS.ClockCurve.FrameArea
