module

public import QS.Proofs.ZeroJoinHighCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The radial polynomial obstruction in all mixed jets. Writing u = ρ²,
W = 2 Nρ, C = bρ², h = ρ k, e = -P'/C, the force equation and the
evolution of W force W to be a quadratic in u with T-constant coefficients.
In the normal equation the leading coefficient then vanishes as a full jet.
This also kills its normal derivative, so the next coefficient vanishes
without an area argument. -/

public section

namespace QS.Meridian.High.Directions

variable {R : Type} [CommRing R] (D : Directions R)

theorem dnum (i : Bool) (n : ℕ) : D.d i (n : R) = 0 := by
  simpa only [nsmul_eq_mul,mul_one,D.d_one,mul_zero] using map_nsmul (D.d i) n (1:R)

theorem d2 (i : Bool) : D.d i 2 = 0 := by simpa using D.dnum i 2
theorem d3 (i : Bool) : D.d i 3 = 0 := by simpa using D.dnum i 3
theorem d4 (i : Bool) : D.d i 4 = 0 := by simpa using D.dnum i 4

variable [IsDomain R] [CharZero R]

theorem topCoeffs {u a b c d e : R} (hu : D.d false u ≠ 0)
    (ha : D.d false a = 0) (hb : D.d false b = 0) (hc : D.d false c = 0)
    (hd : D.d false d = 0) (he : D.d false e = 0)
    (hp : a + b*u + c*u^2 + d*u^3 + e*u^4 = 0) : c = 0 ∧ e = 0 := by
  have h₁ : b + 2*c*u + 3*d*u^2 + 4*e*u^3 = 0 := by
    apply mul_right_cancel₀ hu
    have h := congrArg (D.d false) hp
    simp only [map_add,D.prod,D.pow,ha,hb,hc,hd,he,map_zero] at h
    norm_num at h
    linear_combination h
  have h₂ : c + 3*d*u + 6*e*u^2 = 0 := by
    apply mul_right_cancel₀ hu
    apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
    have h := congrArg (D.d false) h₁
    simp only [map_add,D.prod,D.pow,hb,hc,hd,he,D.d2,D.d3,D.d4,map_zero] at h
    norm_num at h
    linear_combination h
  have h₃ : d + 4*e*u = 0 := by
    apply mul_right_cancel₀ hu
    apply mul_left_cancel₀ (show (3:R) ≠ 0 by norm_num)
    have h := congrArg (D.d false) h₂
    have h₆ : D.d false 6 = 0 := by simpa using D.dnum false 6
    simp only [map_add,D.prod,D.pow,hc,hd,he,D.d3,h₆,map_zero] at h
    norm_num at h
    linear_combination h
  have h₄ : e = 0 := by
    apply mul_right_cancel₀ hu
    apply mul_left_cancel₀ (show (4:R) ≠ 0 by norm_num)
    have h := congrArg (D.d false) h₃
    simp only [map_add,D.prod,hd,he,D.d4,map_zero] at h
    linear_combination h
  simp [h₄] at h₃
  exact ⟨by simpa [h₄,h₃] using h₂,h₄⟩

omit [IsDomain R] [CharZero R] in
private theorem polynomial {C u W a d e : R}
    (hx : C * D.d true u = W*u)
    (hn : 2*C*D.d true W = W^2-4)
    (hp : W = a + d*u + e*u^2) :
    (a^2 - 4 - 2*C*D.d true a) + (-(2*C*D.d true d))*u +
    (-d^2 - 2*a*e - 2*C*D.d true e)*u^2 + (-(4*d*e))*u^3 + (-(3*e^2))*u^4 = 0 := by
  have h := congrArg (D.d true) hp
  simp only [map_add,D.prod,D.pow] at h
  norm_num at h
  rw [hp] at hn hx h
  linear_combination -hn + 2*C*h + (2*d+4*e*u)*hx

theorem quartic {C u W h e : R}
    (hu : IsUnit u) (ht : D.d false u ≠ 0)
    (hc : D.d false C = 0) (he : D.d false e = 0)
    (hcomm : ∀ v, D.d false v = 0 → D.d false (D.d true v) = 0)
    (hx : C * D.d true u = W*u) (hn : 2*C*D.d true W = W^2-4)
    (hw : u * D.d false W = -h * D.d false u)
    (hf : h + W = D.d true C - e*u^2) : h = 0 := by
  let a := D.d true C
  have ha : D.d false a = 0 := hcomm _ hc
  change h + W = a - e*u^2 at hf
  obtain ⟨d,hp⟩ : ∃ d, W = a + d*u + e*u^2 := by
    obtain ⟨v,hv⟩ := hu.exists_right_inv
    exact ⟨(W-a-e*u^2)*v,by linear_combination -(W-a-e*u^2)*hv⟩
  have hd : D.d false d = 0 := by
    apply mul_right_cancel₀ hu.ne_zero
    apply mul_right_cancel₀ hu.ne_zero
    have h₀ := congrArg (D.d false) hp
    simp only [map_add,D.prod,D.pow,ha,he] at h₀
    norm_num at h₀
    rw [hp] at hf
    linear_combination hw - u*h₀ - D.d false u * hf
  have H := D.polynomial hx hn hp
  have HH := D.topCoeffs ht (a := a^2 - 4 - 2*C*D.d true a)
    (b := -(2*C*D.d true d)) (c := -d^2 - 2*a*e - 2*C*D.d true e)
    (d := -(4*d*e)) (e := -(3*e^2))
    (by simp [D.prod,D.pow,ha,hc,D.d2,D.d4,hcomm _ ha])
    (by simp [D.prod,hc,D.d2,hcomm _ hd])
    (by simp [D.prod,D.pow,ha,hc,hd,he,D.d2,hcomm _ he])
    (by simp [D.prod,D.d4,hd,he]) (by simp [D.prod,D.d3,D.pow,he]) H
  have he₀ := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (neg_eq_zero.mp HH.2)).resolve_left
    (by norm_num))
  have hd₀ : d = 0 := by
    have he' := HH.1
    rw [he₀,map_zero] at he'
    exact eq_zero_of_pow_eq_zero (n := 2) (by simpa using he')
  simp [hd₀,he₀] at hp
  simpa [he₀,hp] using hf

end QS.Meridian.High.Directions
