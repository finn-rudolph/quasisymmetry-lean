module

public import QS.Lib.ParticularAlgDynamics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.EndPoint

noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R] (D : Derivation ℂ R R)

theorem Dnum (m : ℕ) [m.AtLeastTwo] : D (OfNat.ofNat m) = 0 :=
  D.map_natCast m

/-- Differentiate a linear relation and eliminate eigenvalues
14, 11, 10, 8, then 7. Works also in a nonreduced fibre. -/
theorem separate {a b c d e f : R}
    (ha : -2*D a = 6*a) (hb : -2*D b = 7*b) (hc : -2*D c = 8*c)
    (hd : -2*D d = 10*d) (he : -2*D e = 11*e) (hf : -2*D f = 14*f)
    (h : a+b+c+d+e+f = 0) : a = 0 ∧ b = 0 := by
  have h₁ : 8*a+7*b+6*c+4*d+3*e = 0 := by
    have ht := congrArg D h
    simp only [map_add,map_zero] at ht
    linear_combination 14*h + 2*ht + ha + hb + hc + hd + he + hf
  have h₂ : 40*a+28*b+18*c+4*d = 0 := by
    have ht := congrArg D h₁
    simp [Dnum D 8, Dnum D 7, Dnum D 6, Dnum D 4, Dnum D 3, D.leibniz, smul_eq_mul] at ht
    linear_combination 11*h₁ + 2*ht + 8*ha + 7*hb + 6*hc + 4*hd + 3*he
  have h₃ : 160*a+84*b+36*c = 0 := by
    have ht := congrArg D h₂
    simp [Dnum D 40, Dnum D 28, Dnum D 18, Dnum D 4, D.leibniz, smul_eq_mul] at ht
    linear_combination 10*h₂ + 2*ht + 40*ha + 28*hb + 18*hc + 4*hd
  have h₄ : 320*a+84*b = 0 := by
    have ht := congrArg D h₃
    simp [Dnum D 160, Dnum D 84, Dnum D 36, D.leibniz, smul_eq_mul] at ht
    linear_combination 8*h₃ + 2*ht + 160*ha + 84*hb + 36*hc
  have h₅ : 320*a = 0 := by
    have ht := congrArg D h₄
    simp [Dnum D 320, Dnum D 84, D.leibniz, smul_eq_mul] at ht
    linear_combination 7*h₄ + 2*ht + 320*ha + 84*hb
  rw [h₅,zero_add] at h₄
  exact ⟨(natUnit R 320).mul_left_cancel (h₅.trans (mul_zero _).symm),
    (natUnit R 84).mul_left_cancel (h₄.trans (mul_zero _).symm)⟩

theorem split_modes {j s : R}
    (hj : 2*D (D j) + 11*D j + 14*j = 0)
    (hs : 2*D (D s) + 13*D s + 21*s = 0) :
    ∃ a b f g : R, a+b=s ∧ f+g=3*j ∧ -2*D a=6*a ∧ -2*D b=7*b ∧
      -2*D f=4*f ∧ -2*D g=7*g := by
  refine ⟨2*D s+7*s,-2*D s-6*s,2*D j+7*j,-2*D j-4*j,by ring,by ring,?_,?_,?_,?_⟩
  all_goals simp [Dnum D 2, Dnum D 4, Dnum D 6, Dnum D 7, D.leibniz,smul_eq_mul]
  · linear_combination -2*hs
  · linear_combination 2*hs
  · linear_combination -2*hj
  · linear_combination 2*hj

theorem null_speed {H u j s : R}
    (hH : IsUnit H) (dh : D H = 0) (hu : D u = -2*u)
    (hj : 2*D (D j) + 11*D j + 14*j = 0)
    (hs : 2*D (D s) + 13*D s + 21*s = 0)
    (he : s*(H-u) = u^2+j^2) : s = 0 := by
  obtain ⟨a,b,f,g,hab,hfg,ha,hb,hf,hg⟩ := split_modes D hj hs
  have h₀ : 9*H*a+9*H*b+(-9*u^2-f^2)+(-9*u*a)+(-9*u*b-2*f*g)+(-g^2) = 0 := by
    linear_combination 9*he + 9*(H-u)*hab - (f+g+3*j)*hfg
  have hm := separate D (a := 9*H*a) (b := 9*H*b) (c := -9*u^2-f^2)
    (d := -9*u*a) (e := -9*u*b-2*f*g) (f := -g^2)
  have hv : 9*H*a = 0 ∧ 9*H*b = 0 := by
    apply hm _ _ _ _ _ _ h₀
    all_goals simp only [pow_two,Dnum D 2, Dnum D 9,D.leibniz,smul_eq_mul,dh,hu,map_neg,map_sub]
    · linear_combination 9*H*ha
    · linear_combination 9*H*hb
    · linear_combination -2*f*hf
    · linear_combination -9*u*ha
    · linear_combination -9*u*hb - 2*g*hf - 2*f*hg
    · linear_combination -2*g*hg
  rw [← hab]
  apply ((natUnit R 9).mul hH).mul_left_cancel
  rw [mul_add,hv.1,hv.2,zero_add,mul_zero]

end

end QS.ParticularAlg.EndPoint
