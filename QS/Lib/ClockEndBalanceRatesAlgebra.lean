module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar consequences of the two lower rows at divergent spin. P is the actual positive index of
Y, which need not be that of k. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates

noncomputable section

def column (r s p t g a b : ℂ) :=
  t*((3*p+2*r-2*s-1)*a + p^2-2*p*r+p*s-8*r^2+12*r*s-4+2*(1-r*s)*g)-2*b

def pilot (r s p t a b : ℂ) :=
  (s-1)*(a*t*(2*p^2-4*p*r-5*p-2*r-3)+4*b*r)

structure Balance (r s p : ℚ) (t g a b : ℂ) : Prop where
  pos : 0 < p
  le : p ≤ r
  sign : s = 1 ∨ s = -1
  nt : t ≠ 0
  ma : a ≠ 0 → 2*r = 1
  mb : b ≠ 0 → 2*r+p = 2
  c : column r s p t g a b = 0
  m : pilot r s p t a b = 0

namespace Balance

variable {r s p : ℚ} {t g a b : ℂ} (h : Balance r s p t g a b)
include h

theorem negative (hs : s = -1) : a = 0 ∧ b = 0 := by
  subst s
  have he := h.m
  rw [pilot,Rat.cast_neg,Rat.cast_one] at he
  have hz := (mul_eq_zero.mp he).resolve_left (by norm_num)
  have hr := h.pos.trans_le h.le
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul,zero_add,mul_eq_zero] at hz
    have hn : (r:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hr.ne'
    exact ⟨rfl,by simpa [hn] using hz⟩
  have hb : b = 0 := by by_contra hn; linarith [h.ma ha,h.mb hn,h.le]
  rw [hb,mul_zero,zero_mul,add_zero] at hz
  have he' := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero ha h.nt)
  have ht : 2*p^2-4*p*r-5*p-2*r-3 = 0 := by
    apply (show Function.Injective (fun x : ℚ => (x:ℂ)) from Rat.cast_injective)
    push_cast
    exact he'
  nlinarith [h.le,h.pos]

theorem inner_sign (hg : g = 0) : s = 1 := by
  rcases h.sign with he|he
  · exact he
  obtain ⟨ha,hb⟩ := h.negative he
  have hc := h.c
  rw [column,he,hg,ha,hb,Rat.cast_neg,Rat.cast_one] at hc
  simp only [mul_zero,zero_add,add_zero,sub_zero] at hc
  have ht := (mul_eq_zero.mp hc).resolve_left h.nt
  have hf : p^2-2*p*r+p*(-1)-8*r^2+12*r*(-1)-4 = 0 := by
    apply (show Function.Injective (fun x : ℚ => (x:ℂ)) from Rat.cast_injective)
    push_cast
    exact ht
  nlinarith [h.le,h.pos,sq_nonneg r]

theorem inner_second (hs : p < r) (ha : a = 0) (h₁ : r = 1/2 ∨ r = 1 ∨ r = 3/4)
    (hg : g = 0) : r = 3/4 ∧ p = 1/2 ∧ b = t/4 := by
  have hc := h.c
  rw [column,h.inner_sign hg,hg,ha,Rat.cast_one] at hc
  have hb : b ≠ 0 := by
    intro e
    rw [e] at hc
    simp only [mul_zero,zero_add,add_zero,sub_zero] at hc
    have ht := (mul_eq_zero.mp hc).resolve_left h.nt
    have hf : p^2-2*p*r+p*1-8*r^2+12*r*1-4 = 0 := by
      apply (show Function.Injective (fun x : ℚ => (x:ℂ)) from Rat.cast_injective)
      push_cast
      exact ht
    rcases h₁ with hr|hr|hr
    · rw [hr] at hf
      nlinarith [h.pos]
    · rw [hr] at hf
      have hp : p < 1 := by linarith [hs]
      nlinarith [h.pos]
    · rw [hr] at hf
      nlinarith [sq_nonneg (p-1/4)]
  have hr : r = 3/4 := by rcases h₁ with hr|hr|hr <;> linarith [h.mb hb,h.le,h.pos]
  have hp : p = 1/2 := by linarith [h.mb hb]
  refine ⟨hr,hp,?_⟩
  rw [hr,hp] at hc
  push_cast at hc
  linear_combination -hc/2

theorem fast_unmatched (ha : a = 0) (hb : b = 0) (hp : p = r) :
    r*s = 1 ∨ 9*(r:ℂ)*s + 2*g - 4 = 0 := by
  have hc := h.c
  rw [column,ha,hb,hp,mul_zero,mul_zero,sub_zero] at hc
  have ht := (mul_eq_zero.mp hc).resolve_left h.nt
  have hs : (s:ℂ)^2 = 1 := by rcases h.sign with e|e <;> norm_num [e]
  have he : ((r:ℂ)*s-1)*(9*(r:ℂ)*s+2*g-4) = 0 := by linear_combination 9*(r:ℂ)^2*hs - ht
  rcases mul_eq_zero.mp he with he|he
  · exact Or.inl (by exact_mod_cast sub_eq_zero.mp he)
  · exact Or.inr he

theorem fast_matched (hb : b ≠ 0) (hp : p = r) (hg : g = t^2) :
    s = 1 ∧ r = 2/3 ∧ 3*b = t*(t^2+1) := by
  have hs := h.sign.resolve_right (fun he => hb (h.negative he).2)
  have hr : r = 2/3 := by linarith [h.mb hb]
  have ha : a = 0 := by by_contra hn; linarith [h.ma hn]
  refine ⟨hs,hr,?_⟩
  have hc := h.c
  rw [column,hp,hs,hr,hg,ha] at hc
  push_cast at hc
  linear_combination -3*hc/2

end Balance

end

end QS.ClockCurve.Curve.Rates
