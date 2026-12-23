module

public import QS.Proofs.FlatFrontierDynamics
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-! Linear identities on a meridian. The same coefficient matrices
multiply XU and XW in the differentiated rows. Their derivatives are
included in the right hand sides. Forcing times R is estimated before
inversion, at the square of the amplitude. -/

@[expose] public section

namespace QS.FrontierOrbit

/-- Transport equations with their first transverse derivatives at one point.
The phase derivatives are built into dV and dR. -/
structure Transport (f : Path) (C Λ B δ t : ℝ) (A : Vec →ₗ[ℂ] Vec)
    (b : Vec →ₗ[ℂ] ℂ) (p : ℂ) : Prop where
  fast : ∀ v, ‖A v‖ ≤ C * Λ * ‖v‖
  slow : ∀ v, ‖b v‖ ≤ C * ‖v‖
  scalar : ‖p‖ ≤ C
  U : ‖f.dU t - A (f.U t)‖ ≤ δ * B
  W : ‖f.dW t - (b (f.U t) + p * f.W t)‖ ≤ δ * B
  V : ‖f.dV t - A (f.V t)‖ ≤ C * Λ * B
  R : ‖f.dR t - (b (f.V t) + p * f.R t)‖ ≤ C * B
  Uprod : ‖f.R t‖ * ‖f.dU t - A (f.U t)‖ ≤ C * B^2
  Wprod : ‖f.R t‖ * ‖f.dW t - (b (f.U t) + p * f.W t)‖ ≤ C * B^2

/-- Constraint test with the slow column. L₀ is the leading matrix. y is a small
preimage of the leading slow column, with the opposite sign. -/
structure Test (f : Path) (C Λ B δ t s : ℝ) (L L₀ : Vec →ₗ[ℂ] Vec)
    (h y : Vec) : Prop where
  lower : ∀ v, |s| * ‖v‖ ≤ C * ‖L₀ v‖
  next : ∀ v, Λ * ‖L₀ v - L v‖ ≤ C * ‖v‖
  preimage : ‖y‖ ≤ δ
  column : Λ * ‖L y + h‖ ≤ C * δ
  row : Λ * ‖L (f.U t) + f.W t • h‖ ≤ δ * B
  rowX : ‖L (f.V t) + f.R t • h‖ ≤ C * B
  product : ‖f.R t‖ * ‖L (f.U t) + f.W t • h‖ ≤ C * B^2

variable {f : Path} {C Λ B δ t s : ℝ} {L L₀ : Vec →ₗ[ℂ] Vec} {h y : Vec}
    (ht : Test f C Λ B δ t s L L₀ h y) (hc : 1 ≤ C) (hl : 1 ≤ Λ)
    (hs : C^2 + C ≤ Λ * |s|)

include ht hc hl hs

theorem Test.solve (v : Vec) : ‖v‖ ≤ Λ * ‖L v‖ := by
  have hc' := zero_lt_one.trans_le hc
  have hl' := zero_lt_one.trans_le hl
  have h1 := mul_le_mul_of_nonneg_right hs (norm_nonneg v)
  have h2 := mul_le_mul_of_nonneg_left (ht.lower v) hl'.le
  have h3 := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (L₀ v) (L v))
    (mul_pos hc' hl').le
  have h4 := mul_le_mul_of_nonneg_left (ht.next v) hc'.le
  apply le_of_mul_le_mul_left _ hc'
  linarith

theorem Test.small (hb : 0 < B) (_hd : 0 ≤ δ) (hw : ‖f.W t‖ ≤ B) :
    ‖f.U t‖ ≤ (C+2)*δ*B := by
  have hl' := zero_lt_one.trans_le hl
  have hc' := zero_lt_one.trans_le hc
  have he : L (f.U t - f.W t • y) =
      (L (f.U t) + f.W t • h) - f.W t • (L y + h) := by
    rw [map_sub,map_smul,smul_add]
    abel
  have ha := ht.solve hc hl hs (f.U t - f.W t • y)
  rw [he] at ha
  have hu := ha.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hl'.le)
  rw [norm_smul,mul_add,mul_left_comm Λ ‖f.W t‖] at hu
  have h1 := norm_le_norm_sub_add (f.U t) (f.W t • y)
  rw [norm_smul] at h1
  have h2 := mul_le_mul hw ht.column (by positivity) hb.le
  have h3 := mul_le_mul hw ht.preimage (norm_nonneg _) hb.le
  linarith [ht.row]

theorem Test.wedge (hb : 0 < B) (hw : ‖f.W t‖ ≤ B) :
    ‖f.wedge t‖ ≤ (2*C) * Λ * B^2 := by
  have hl' := zero_lt_one.trans_le hl
  have he : L (f.wedge t) =
      f.W t • (L (f.V t) + f.R t • h) - f.R t • (L (f.U t) + f.W t • h) := by
    rw [Path.wedge,map_sub,map_smul,map_smul,smul_add,smul_add,smul_comm (f.W t) (f.R t)]
    abel
  have ha := ht.solve hc hl hs (f.wedge t)
  rw [he] at ha
  refine ha.trans (le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hl'.le) ?_)
  rw [norm_smul,norm_smul]
  have h1 := mul_le_mul hw ht.rowX (norm_nonneg _) hb.le
  have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 ht.product) hl'.le
  linarith

end QS.FrontierOrbit
