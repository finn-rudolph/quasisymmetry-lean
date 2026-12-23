module

public import QS.Proofs.FlatFrontierLinearTest
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-! Transport the transverse wedge. The terms of size n and all uncontrolled transverse
derivatives cancel exactly before estimation. -/

public section

namespace QS.FrontierOrbit.Transport

variable {f : Path} {C K Λ B δ ε t : ℝ} {A : Vec →ₗ[ℂ] Vec} {b : Vec →ₗ[ℂ] ℂ}
  {p : ℂ} (ht : Transport f C Λ B δ t A b p) (hc : 1 ≤ C) (hK : 2*C ≤ K)
  (hl : 1 ≤ Λ) (hb : 0 < B) (hw : ‖f.W t‖ ≤ B) (he : δ ≤ ε) (hd : 0 ≤ δ)

include hc hK

private theorem larger : 1 ≤ K ∧ C ≤ K := by
  constructor <;> linarith

include ht hb hd he

theorem first : 1 ≤ Λ → ‖f.dU t‖ ≤ K * Λ * (‖f.U t‖ + ε * B) := by
  intro hl
  have ⟨hk,hc'⟩ := larger hc hK
  have h1 := (norm_le_norm_sub_add (f.dU t) (A (f.U t))).trans (add_le_add ht.U (ht.fast _))
  have h2 := mul_le_mul_of_nonneg_right he hb.le
  have h3 := le_mul_of_one_le_left (mul_nonneg (hd.trans he) hb.le)
    (one_le_mul_of_one_le_of_one_le hk hl)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (zero_le_one.trans hl))
    (norm_nonneg (f.U t))
  linarith

theorem second : ‖f.dW t‖ ≤ K * (‖f.W t‖ + (‖f.U t‖ + ε * B)) := by
  have ⟨hk,hc'⟩ := larger hc hK
  have h1 := (norm_le_norm_sub_add (f.dW t) (b (f.U t) + p * f.W t)).trans
    (add_le_add ht.W ((norm_add_le _ _).trans (add_le_add (ht.slow _)
      ((norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right ht.scalar (norm_nonneg _))))))
  have h2 := mul_le_mul_of_nonneg_right he hb.le
  have h3 := le_mul_of_one_le_left (mul_nonneg (hd.trans he) hb.le) hk
  linarith [mul_le_mul_of_nonneg_right hc' (norm_nonneg (f.U t)),
    mul_le_mul_of_nonneg_right hc' (norm_nonneg (f.W t))]

omit hd he in
include hl hw in
theorem firstX :
    ‖f.W t • f.dV t - f.R t • f.dU t‖ ≤ K * Λ * (‖f.wedge t‖ + B^2) := by
  have hl' := zero_lt_one.trans_le hl
  have hc' := zero_lt_one.trans_le hc
  have h1 := (mul_le_mul hw ht.V (norm_nonneg _) hb.le)
  have h2 := ht.Uprod.trans (le_mul_of_one_le_left (by positivity) hl)
  have he : f.W t • f.dV t - f.R t • f.dU t =
      f.W t • (f.dV t - A (f.V t)) - f.R t • (f.dU t - A (f.U t)) + A (f.wedge t) := by
    rw [Path.wedge,smul_sub,smul_sub,map_sub,map_smul,map_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (ht.fast _)).trans ?_)
  rw [norm_smul,norm_smul]
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hl'.le)
    (show 0 ≤ ‖f.wedge t‖ + B^2 by positivity)
  have h4 : 0 ≤ C * Λ * ‖f.wedge t‖ := by positivity
  linarith

omit hd he in
include hw in
theorem secondX :
    ‖f.W t * f.dR t - f.R t * f.dW t‖ ≤ K * (‖f.wedge t‖ + B^2) := by
  have hc' := zero_lt_one.trans_le hc
  have h1 := mul_le_mul hw ht.R (norm_nonneg _) hb.le
  have he : f.W t * f.dR t - f.R t * f.dW t =
      f.W t * (f.dR t - (b (f.V t) + p * f.R t)) -
      f.R t * (f.dW t - (b (f.U t) + p * f.W t)) + b (f.wedge t) := by
    rw [Path.wedge,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (ht.slow _)).trans ?_)
  rw [norm_mul,norm_mul]
  have h3 := mul_le_mul_of_nonneg_right hK (show 0 ≤ ‖f.wedge t‖ + B^2 by positivity)
  have h4 : 0 ≤ C * ‖f.wedge t‖ := by positivity
  linarith [ht.Wprod]

end QS.FrontierOrbit.Transport
