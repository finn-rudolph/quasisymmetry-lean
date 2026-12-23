module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Work with twice the Euler derivation so all weights are integral. This avoids square roots of
k, a description of the constants, or choosing a place of k. -/

public section

namespace QS.IndependentClock.Euler

variable {F : Type*} [Field F] [CharZero F] (D : Derivation ℤ F F)

omit [CharZero F] in
private theorem D_num (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n) = 0 := by
  exact D.map_natCast n

private theorem separate {a b c d e f : F}
    (ha : D a = 0) (hb : D b = b) (hc : D c = 2*c) (hd : D d = 4*d)
    (he : D e = 5*e) (hf : D f = 8*f)
    (hs : a+b+c+d+e+f = 0) : c = 0 ∧ d = 0 ∧ f = 0 := by
  have h₁ := congrArg D hs
  simp only [map_add, ha, hb, hc, hd, he, hf, map_zero, zero_add] at h₁
  have h₂ : 2*c+12*d+20*e+56*f = 0 := by
    have hh := congrArg D h₁
    simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, D_num D 2, D_num D 4, D_num D 5, D_num D 8, hb, hc, hd, he, hf] at hh
    linear_combination hh - h₁
  have h₃ : 24*d+60*e+336*f = 0 := by
    have hh := congrArg D h₂
    simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, D_num D 2, D_num D 12, D_num D 20, D_num D 56, hc, hd, he, hf] at hh
    linear_combination hh - 2*h₂
  have h₄ : 60*e+1344*f = 0 := by
    have hh := congrArg D h₃
    simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, D_num D 24, D_num D 60, D_num D 336, hd, he, hf] at hh
    linear_combination hh - 4*h₃
  have h₅ : f = 0 := by
    have hh := congrArg D h₄
    simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, D_num D 60, D_num D 1344, he, hf] at hh
    linear_combination (hh - 5*h₄) / 4032
  have h₆ : e = 0 := by linear_combination (h₄ - 1344*h₅) / 60
  have h₇ : d = 0 := by linear_combination (h₃ - 60*h₆ - 336*h₅) / 24
  exact ⟨by linear_combination (h₂ - 12*h₇ - 20*h₆ - 56*h₅) / 2, h₇, h₅⟩

private theorem components {K d I c v : F} (hK : D K = 4*K) (hd : D d = 0)
    (hi : D I = 0) (hc : D c = 0) (hv : D v = v)
    (h : 8*(12*I-c)*c + (96*I-14*c)*v + (-7*v^2) +
      ((-96*d*I + 56*d*c - 144*c)*K) + ((62*d-156)*v*K) + (64*d*(3-d)*K^2) = 0) :
    -7*v^2 = 0 ∧ (-96*d*I + 56*d*c - 144*c)*K = 0 ∧ 64*d*(3-d)*K^2 = 0 := by
  refine separate D ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals
    simp only [sq, map_add, map_neg, map_sub, Derivation.leibniz, smul_eq_mul,
      D_num D 8, D_num D 12, D_num D 96, D_num D 14, D_num D 7, D_num D 56,
      D_num D 144, D_num D 62, D_num D 156, D_num D 64, D_num D 3, hK, hd, hi, hc, hv]
    ring

/-- Γ=P=0 in the free-conic calculation forces the special offset.
Here K=k², I=I₂², U=k∂ₖG and V=(k∂ₖ)²G. -/
theorem forced {K G U V d I : F} (hk : K ≠ 0) (hg : G ≠ 0)
    (hK : D K = 4*K) (hd : D d = 0) (hi : D I = 0)
    (hG : D G = 2*U) (hU : D U = 2*V)
    (hΓ : 4*V - 2*U + d*K = 0)
    (hP : -8*V + 6*U - 4*G + 4*I - 6*K - (2*U+K)*(U/G) = 0) :
    d = 3 ∧ G = I - K/4 ∧ 4*U + 2*K = 0 := by
  let v := 24*U + 4*d*K
  let c := 12*G - v + d*K
  have hv : D v = v := by
    unfold v
    simp only [map_add, Derivation.leibniz, smul_eq_mul, D_num D 24, D_num D 4, hK, hd, hU]
    linear_combination 12*hΓ
  have hc : D c = 0 := by
    unfold c
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, D_num D 12, hK, hd, hv, hG]
    unfold v
    ring
  have hP' : (-8*V+6*U-4*G+4*I-6*K)*G - (2*U+K)*U = 0 := by
    rw [← mul_div_assoc] at hP
    exact sub_eq_zero.mpr ((eq_div_iff hg).mp (sub_eq_zero.mp hP))
  obtain ⟨hv', hc', hd'⟩ := components D hK hd hi hc hv (by
    unfold c v
    linear_combination 288*hP' + 576*G*hΓ)
  have hv0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hv').resolve_left (by norm_num))
  have hd₀ : d = 3 := by
    have h1 := (mul_eq_zero.mp hd').resolve_right (pow_ne_zero _ hk)
    rcases mul_eq_zero.mp h1 with h₂ | h₂
    · have he := (mul_eq_zero.mp h₂).resolve_left (by norm_num)
      have hcn := (mul_eq_zero.mp hc').resolve_right hk
      rw [he] at hcn
      exfalso
      apply hg
      unfold c at hcn
      rw [he, hv0] at hcn
      linear_combination -hcn / 1728
    · exact (sub_eq_zero.mp h₂).symm
  have hcn := (mul_eq_zero.mp hc').resolve_right hk
  rw [hd₀] at hcn
  unfold c at hcn
  rw [hd₀, hv0] at hcn
  unfold v at hv0
  rw [hd₀] at hv0
  exact ⟨hd₀, by linear_combination hcn / 288, by linear_combination hv0 / 6⟩

/-- Apply the dichotomy from the acceleration row. In the second branch
the Euler derivative of the vanishing slope supplies V directly. -/
theorem special {K G U V d I : F} (hk : K ≠ 0) (hg : G ≠ 0)
    (hK : D K = 2*K) (hd : D d = 0) (hi : D I = 0)
    (hG : D G = U) (hU : D U = V)
    (hP : -8*V + 6*U - 4*G + 4*I - 6*K - (2*U+K)*(U/G) = 0)
    (h : 4*V - 2*U + d*K = 0 ∨ 4*U + 2*K = 0) : G = I - K/4 := by
  rcases h with hΓ | hs
  · exact (forced (D+D) hk hg (by change D K + D K = _; rw [hK]; ring)
      (by change D d + D d = _; rw [hd, add_zero]) (by change D I + D I = _; rw [hi, add_zero])
      (by change D G + D G = _; rw [hG]; ring)
      (by change D U + D U = _; rw [hU]; ring) hΓ hP).2.1
  have ht := congrArg D hs
  simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, D_num D 4, D_num D 2, hU, hK] at ht
  rw [show 2*U+K = 0 by linear_combination hs / 2, zero_mul, sub_zero] at hP
  linear_combination -hP/4 - ht/2 + 3*hs/8

end QS.IndependentClock.Euler
