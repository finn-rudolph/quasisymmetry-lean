module

public import QS.Lib.IndependentClockDimensionPolynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Leading coefficients of derivatives in a free variable with
Riccati velocity. The cases with quadratic and affine coefficient
velocities have different leading differentiation rules. -/

public section

namespace QS.IndependentClock.Layers

open IntermediateField MomentField

variable {K : Type*} [Field K] [Algebra ℝ K] {R : IntermediateField ℝ K}
  {D : Derivation ℤ K K} {P Q J : K → K} {x y a b c : K} {n : ℕ}

variable (s : Layers R x D P Q J)
include s

theorem lower (ha : a ∈ R) : Deg R x 1 (D a-P a*x^2) := by
  rw [s.eq _ ha, add_assoc, add_sub_cancel_left]
  exact (Deg.var.coeff_mul (s.mid.mem _ ha)).add (.const (s.low.mem _ ha))

theorem leading_two (hd : Deg R x 2 (D x)) (ha : a ∈ R)
    (he : Deg R x n (y-a*x^(n+1))) :
    Deg R x (n+2) (D y-P a*x^(n+3)) := by
  have hh := he.derive s.bound (hd.mono (by decide))
  rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hh
  have hp : Deg R x (n+2) (D (x^(n+1))) := by
    rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    exact ((Deg.X R x n).mul hd).coeff_mul (IntermediateField.natCast_mem R (n+1))
  have ht := ((Deg.X R x (n+1)).mul (s.lower ha))
  rw [show D y-P a*x^(n+3) = (D y - (a*D (x^(n+1))+x^(n+1)*D a)) +
      a*D (x^(n+1)) + x^(n+1)*(D a-P a*x^2) by ring]
  exact (hh.add (hp.coeff_mul ha)).add ht

theorem monomial (hd : D x-x^2 ∈ R) (ha : a ∈ R) (ha' : P a = 0) :
    Deg R x (n+1) (D (a*x^(n+1))-(Q a+((n+1 : ℕ) : K)*a)*x^(n+2)) := by
  have ht := s.eq a ha
  rw [ha', zero_mul, zero_add] at ht
  rw [Derivation.leibniz, ht, smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  have he : a * (↑(n+1) * (x^n * D x)) + x^(n+1)*(Q a*x+J a) -
      (Q a+↑(n+1)*a)*x^(n+2) =
      a*(↑(n+1)*(x^n*(D x-x^2))) + x^(n+1)*J a := by ring
  rw [he]
  exact ((((Deg.X R x n).mul_coeff hd).coeff_mul (IntermediateField.natCast_mem R (n+1))).coeff_mul ha
    |>.mono (Nat.le_succ _)).add ((Deg.X R x _).mul_coeff (s.low.mem _ ha))

theorem leading_one (hd : D x-x^2 ∈ R) (hp : ∀ z ∈ R, P z = 0) (ha : a ∈ R)
    (he : Deg R x n (y-a*x^(n+1))) :
    Deg R x (n+1) (D y-(Q a+((n+1 : ℕ) : K)*a)*x^(n+2)) := by
  have hx : Deg R x 2 (D x) := by
    simpa only [sub_add_cancel] using (Deg.const hd).add (Deg.X R x 2)
  have hh := he.derive (s.affine hp) hx
  rw [map_sub] at hh
  have ht := hh.add (s.monomial (n := n) hd ha (hp _ ha))
  rwa [sub_add_sub_cancel] at ht

/-- The potential fourth coefficient vanishes when the quadratic
coefficient of W comes from the coefficient field. -/
theorem cubic (hd : D x-x^2 ∈ R)
    (ha : a ∈ R) (ha' : P a = 0) (hb : b ∈ R) (hc : c ∈ R)
    (he : y = a*x^2+b*x+c) :
    Deg R x 2 (D y-(Q a+2*a+P b)*x^3) := by
  have hx : Deg R x 2 (D x) := by
    simpa only [sub_add_cancel] using (Deg.const hd).add (Deg.X R x 2)
  have h₁ := s.monomial (n := 1) hd ha ha'
  simp only [one_add_one_eq_two] at h₁
  have h₂ := s.leading_two (n := 0) (y := b*x+c) hx hb
    (by rw [pow_one, add_sub_cancel_left]; exact .coeff hc)
  rw [he, add_assoc, map_add, add_mul, add_sub_add_comm]
  exact h₁.add h₂

end QS.IndependentClock.Layers
