module

public import QS.Proofs.TransverseEndChoose
public import QS.Proofs.TransverseEndEuler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

/-! Compatible embeddings of the complex constants into the germ and residue fields. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

variable {z : Jet F} {s : Scale o z.K E} {J : F}

private def embedComplex (r : ℝ →+* E) (l : E) (h : l^2 = -1) : ℂ →+* E where
  toFun a := r a.re + r a.im*l
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp only [Complex.add_re,Complex.add_im,map_add];ring
  map_mul' a b := by
    simp only [Complex.mul_re,Complex.mul_im,map_add,map_sub,map_mul]
    linear_combination -r a.im*r b.im*h

structure ComplexChart (z : Jet F) (s : Scale o z.K E) (J : F) where
  coef : ℂ →+* F
  res : ℂ →+* E
  re : ∀ r : ℝ, coef (r:ℂ) = algebraMap ℝ F r
  re' : ∀ r : ℝ, res (r:ℂ) = s.real r
  mem : ∀ a, coef a ∈ z.curve J
  diff : ∀ a, z.D (coef a) = 0
  top : ∀ a, s.Top (coef a) 0 (res a)

theorem complexChart (s : Scale o z.K E) (j : J^2 = -1) (h : Flow z) :
    Nonempty (ComplexChart z s J) := by
  obtain ⟨L,l⟩ := signAt s j
  refine ⟨embedComplex (algebraMap ℝ F) J j,embedComplex s.real L l.image,?_,?_,?_,?_,?_⟩
  · intro a; simp [embedComplex]
  · intro a; simp [embedComplex]
  · intro a
    exact add_mem ((z.curve J).algebraMap_mem a.re) (mul_mem ((z.curve J).algebraMap_mem a.im) l.mem)
  · intro a
    have d := congrArg z.D j
    rw [h.der.sq,h.der.neg,h.der.one,neg_zero] at d
    have i : J ≠ 0 := by intro e;rw [e] at j;norm_num at j
    have t := (mul_eq_zero.mp d).resolve_left (mul_ne_zero (by norm_num) i)
    change z.D (algebraMap ℝ F a.re + algebraMap ℝ F a.im*J) = 0
    rw [h.der.add,h.der.const,h.der.const_mul,t,mul_zero,add_zero]
  exact fun a => (s.const a.re).add ((s.const a.im).times l.top)

theorem ComplexChart.liftSquare (c : ComplexChart z s J) (A : E)
    (h : A^2 = -119795/3711) : ∃ S : ℂ, S^2 = -119795/3711 ∧ c.res S = A := by
  let r : ℝ := Real.sqrt (119795/3711)
  have k : r^2 = 119795/3711 := Real.sq_sqrt (by norm_num)
  let S := (r:ℂ)*Complex.I
  have e : S^2 = -119795/3711 := by
    rw [show S=(r:ℂ)*Complex.I from rfl,mul_pow,Complex.I_sq,← Complex.ofReal_pow,k]
    push_cast
    ring
  have b : c.res S^2 = A^2 := by rw [← map_pow,e,h,map_div₀,map_neg,map_ofNat,map_ofNat]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with u|u
  · exact ⟨S,e,u⟩
  exact ⟨-S,by rw [neg_sq,e],by rw [map_neg,u,neg_neg]⟩

end

end QS.RankTransverse.V
