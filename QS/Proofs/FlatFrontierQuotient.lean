module

public import QS.Proofs.FlatFrontierDynamics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! The quotient R/W removes transverse amplitude variation. The residual real phase is periodic
and must have a critical point. -/

public section

namespace QS.FrontierOrbit

open Set Filter Topology

variable {f : Path} {L K Λ : ℝ} (r : Regular f L K Λ) {x : ℝ}

theorem wedge_eq (hn : f.W x ≠ 0) : f.W x • f.Y x = f.wedge x := by
  rw [Path.Y,smul_sub,smul_smul,Path.Z,mul_div_cancel₀ _ hn]
  rfl

theorem residual_Z (hn : f.W x ≠ 0) :
    f.W x ^ 2 * f.dZ x = f.W x * f.dR x - f.R x * f.dW x := by
  unfold Path.dZ Path.Z
  field_simp

theorem residual_Y (hn : f.W x ≠ 0) :
    f.W x • (f.dY x + f.dZ x • f.U x) = f.W x • f.dV x - f.R x • f.dU x := by
  rw [Path.dY,sub_add_cancel,smul_sub,smul_smul,Path.Z,mul_div_cancel₀ _ hn]

include r

theorem deriv_Z (hn : f.W x ≠ 0) :
    HasDerivAt f.Z (Complex.I * f.c x + f.dZ x) x := by
  refine ((r.slowX x).hasDerivAt.div (r.slow x).hasDerivAt hn).congr_deriv ?_
  rw [div_eq_iff (pow_ne_zero _ hn),add_mul,mul_comm (f.dZ _),residual_Z hn]
  unfold Path.dR Path.dW
  ring

theorem deriv_Y (hn : f.W x ≠ 0) :
    HasDerivAt f.Y ((Complex.I * f.a x) • f.Y x + f.dY x) x := by
  refine ((r.fastX x).hasDerivAt.sub ((deriv_Z r hn).smul (r.fast x).hasDerivAt)).congr_deriv ?_
  unfold Path.Y Path.dY Path.dV Path.dU
  module

theorem critical (hn : ∀ x, f.W x ≠ 0) :
    ∃ x, Λ^2 ≤ K * ‖f.dZ x‖ := by
  let h (x : ℝ) := (f.Z x).im + f.g x
  have hd (t) : HasDerivAt h (f.c t + (f.dZ t).im + deriv f.g t) t := by
    have H := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (deriv_Z r (hn t))
    refine (H.add (r.shift t).hasDerivAt).congr_deriv ?_
    simp [Complex.mul_im]
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h0 : h 0 = h L := by
    have hp : Function.Periodic h L := fun t => by
      simp only [h,Path.Z,r.period t,r.periodX t,r.periodG t]
    simpa using (hp 0).symm
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_zero r.pos hc.continuousOn h0 (fun t _ => hd t)
  refine ⟨x,(r.shear x).trans (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans r.constant))⟩
  rw [show f.c x + deriv f.g x = -(f.dZ x).im by linarith,abs_neg]
  exact Complex.abs_im_le_norm _

end QS.FrontierOrbit
