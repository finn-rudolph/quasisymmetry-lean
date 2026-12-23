module

public import QS.Proofs.FlatFrontierPole
import QS.Proofs.FlatFrontierRowElim
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact transport of the scaled source jet. -/

public section

namespace QS.FrontierRows

open Set FlatCollar FrontierStrip FrontierOrbit FlatFixed

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {J : Set ℝ} {r : ℝ} (hJ : d.IsSlopeComponent ε k J r) {n : ℤ} {y : Plane} (hy : y.1 ∈ J)

include hv hG hk hθ hJ hy

theorem P_sigma (n : ℤ) :
    adv d n (d.sigmaMode G n) y = modeMu r n * pole d θ γ (param r n,y) * d.sigmaMode G n y := by
  simp only [adv,Pi.add_apply,Pi.mul_apply,Pi.inv_apply,rate_sigma hv hG hk hθ hJ hy,← rate_pole]
  ring

theorem P_sigma_X (n : ℤ) :
    let a := offset d (chartX θ) (chartX γ) (param r n,y)
    let f := d.sigmaMode G n
    adv d n (chartX f) y =
      modeMu r n * pole d θ γ (param r n,y) * chartX f y + modeMu r n * a * f y := by
  simp only [adv,Pi.add_apply,Pi.mul_apply,Pi.inv_apply,
    rate_sigma_X hv hG hk hθ hJ hy,← rate_pole,← rate_offset]
  ring

theorem P_sigma_XX (n : ℤ) :
    let a := offset d (chartX θ) (chartX γ) (param r n,y)
    let b := offset d (chartX (chartX θ)) (chartX (chartX γ)) (param r n,y)
    let f := d.sigmaMode G n
    adv d n (chartX (chartX f)) y =
      modeMu r n * pole d θ γ (param r n,y) * chartX (chartX f) y +
        2 * (modeMu r n * a) * chartX f y + modeMu r n * b * f y := by
  simp only [adv,Pi.add_apply,Pi.mul_apply,Pi.inv_apply,
    rate_sigma_XX hv hG hk hθ hJ hy,← rate_pole,← rate_offset]
  ring

omit hJ hy in
theorem transport_V {I : Input} (h : I.N = shiftN d θ γ) : I.Transports d ε G k θ γ := by
  intro J r hJ n hn y hy
  have hm := mu_ne r hn
  have hu : freq n ^ 2 * (direction r).2 = (modeMu r n)⁻¹ :=
    eq_inv_of_mul_eq_one_left (freq_mu r hn)
  dsimp only
  funext j
  rw [h]
  fin_cases j
  · change adv d n (d.sigmaMode G n) y = _
    rw [P_sigma hv hG hk hθ hJ hy]
    simp [obsV,shiftN,dotProduct,Fin.sum_univ_succ]
  · change adv d n (fun z => chartX (d.sigmaMode G n) z / modeMu r n) y = _
    rw [P_div,P_sigma_X hv hG hk hθ hJ hy]
    simp [obsV,shiftN,dotProduct,Fin.sum_univ_succ]
    field_simp
  · change adv d n (fun z => chartX (chartX (d.sigmaMode G n)) z / modeMu r n ^ 2) y = _
    rw [P_div,P_sigma_XX hv hG hk hθ hJ hy]
    simp [obsV,shiftN,dotProduct,Fin.sum_univ_succ,param,hu]
    field_simp
    ring

end QS.FrontierRows
