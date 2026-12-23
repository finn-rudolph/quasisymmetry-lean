module

public import QS.Lib.IndependentClockExclusionCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.IntermediateField

/-! Leading jets at an ordinary pole. No ramification parameter:
retain P and Y as actual field elements in the leading expressions. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField LaurentSeries TaylorField

noncomputable section

structure Lead (u : Site) (y z : Ser) (b : ℚ) : Prop where
  bound : OrdGe u.o y (-b)
  small : Higher u.o (y-z) (-b)

variable {u : Site} {f g y z : Ser} {a b d : ℚ}

namespace Lead

theorem right (h : u.Lead f g a) : OrdGe u.o g (-a) := by
  have hh := u.ho.ge_sub h.bound h.small.ge
  rwa [sub_sub_cancel] at hh

theorem refl (h : OrdGe u.o f (-a)) : u.Lead f f a :=
  ⟨h,by rw [sub_self]; exact .zero _ _⟩

theorem zero (h : Higher u.o f (-a)) : u.Lead f 0 a :=
  ⟨h.ge,by rwa [sub_zero]⟩

theorem add (h : u.Lead f g a) (k : u.Lead y z a) : u.Lead (f+y) (g+z) a := by
  refine ⟨u.ho.ge_add h.bound k.bound,?_⟩
  convert h.small.add u.ho k.small using 1
  ring

theorem sub (h : u.Lead f g a) (k : u.Lead y z a) : u.Lead (f-y) (g-z) a := by
  refine ⟨u.ho.ge_sub h.bound k.bound,?_⟩
  convert h.small.sub u.ho k.small using 1
  ring

theorem mul (h : u.Lead f g a) (k : u.Lead y z b) : u.Lead (f*y) (g*z) (a+b) := by
  refine ⟨(u.ho.ge_mul h.bound k.bound).mono (by linarith),?_⟩
  have ht := (k.small.mul_ge u.ho h.right).mono (show -a + -b ≤ -b + -a by linarith)
  convert (h.small.mul_ge u.ho k.bound).add u.ho ht using 1 <;> ring

theorem pow (h : u.Lead f g a) (n : ℕ) : u.Lead (f^n) (g^n) (n*a) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact refl (by rw [neg_zero]; exact .of_eq u.ho.one)
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem scalar (h : u.Lead f g a) (hy : y ∈ u.F) : u.Lead (y*f) (y*g) a := by
  have he : u.Lead y y 0 := refl (by rw [neg_zero]; exact u.bounded hy)
  simpa only [zero_add] using he.mul h

theorem trans (h : u.Lead f y a) (k : u.Lead y z a) : u.Lead f z a := by
  refine ⟨h.bound,?_⟩
  convert h.small.add u.ho k.small using 1
  ring

theorem of_lt (h : u.Lead f g a) (ha : a < b) : u.Lead f 0 b :=
  zero (Higher.of_ge h.bound (neg_lt_neg ha))

theorem grow (h : u.Lead f g a) (ha : a ≤ b) : u.Lead f g b :=
  ⟨h.bound.mono (neg_le_neg ha),h.small.mono (neg_le_neg ha)⟩

end Lead

namespace Ordinary

theorem speed (h : u.Ordinary a) : u.Lead u.P u.P a := Lead.refl (.of_eq h.order)

theorem derivative (h : u.Ordinary a) (k : u.Lead f g b) (hm : f ∈ u.E) :
    u.Lead (LaurentSeries.derivative ℂ f) ((b:Ser)*u.P*g) (b+a) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have he := u.principal hm k.bound (neg_lt_zero.mpr h.positive) h.drift h.speed.bound
  rw [Rat.cast_neg] at he
  have hg := (h.speed.mul k).scalar (u.rational b)
  refine ⟨(u.loss hm k.bound (neg_nonpos.mpr h.positive.le) h.drift.ge
    h.speed.bound).mono (by linarith),?_⟩
  convert he.add u.ho (hg.small.mono (by linarith)) using 1 <;> ring

def product (x : Ser) (a b : Ser) : ℕ → Ser
  | 0 => 1
  | i+1 => (b + i*a) * x * product x a b i

theorem jets (h : u.Ordinary a) (k : u.Lead f g b) (hm : f ∈ u.E) (i : ℕ) :
    u.Lead ((LaurentSeries.derivative ℂ)^[i] f)
      (product u.P a b i * g) (b+i*a) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  induction i with
  | zero => simpa [product] using k
  | succ i ih =>
    have hf (j : ℕ) : (LaurentSeries.derivative ℂ)^[j] f ∈ u.E := by
      induction j with
      | zero => exact hm
      | succ j hj => rw [Function.iterate_succ_apply']; exact u.regular _ hj
    rw [Function.iterate_succ_apply',product]
    convert h.derivative ih (hf i) using 1 <;> push_cast <;> ring

end Ordinary
end
end QS.ClockExclusion.Site
