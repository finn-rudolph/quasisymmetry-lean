module

public import QS.Lib.ClockEndBalanceInteger
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Closure of the domain for truncation through order two or three.
Only the first two integer coefficients and a strict error bound
at half the target order are needed. -/

@[expose] public section

namespace QS.ClockCurve.Curve.IntegerJet

open ActiveClock IntermediateField LaurentSeries TaylorField MomentField

noncomputable section

variable {u : Curve} {w : EndPlace u} {m d : ℕ} {x y : Ser} {a : ℂ}

def Good (J : IntegerJet w m d) (x : Ser) :=
  ∃ (a b : ℂ) (r : Ser), Higher w.o r J.cut ∧ x = c a+c b*J.H+r

variable (J : IntegerJet w m d)

theorem step : AtValue w J.H 0 := by
  rw [AtValue,map_zero,sub_zero]
  exact Or.inr (by rw [J.order]; exact J.positive)

theorem fixed (a : ℂ) : J.Good (c a) := ⟨a,0,0,Or.inl rfl,by simp⟩

theorem good_H : J.Good J.H := ⟨0,1,0,Or.inl rfl,by simp⟩

theorem Hsq (a : ℂ) : Higher w.o (c a*J.H^2) J.cut := by
  have hh := w.law.ge_mul (w.mem.mp (w.const a)) (w.law.ge_pow
    (OrdGe.of_eq J.order) 2)
  apply Higher.of_ge hh
  rw [zero_add,Nat.cast_ofNat]
  exact J.bounds.2

theorem regular {r : Ser} (hr : Higher w.o r J.cut) : r ∈ w.reg :=
  (hr.mono (J.positive.le.trans J.bounds.1)).ge

theorem error_mul {r y : Ser} (hr : Higher w.o r J.cut) (hy : y ∈ w.reg) :
    Higher w.o (r*y) J.cut := by simpa using hr.mul_ge w.law (w.mem.mp hy)

theorem H_D : derivative ℂ J.H = c (-(m:ℂ))*u.P*J.H := by
  rw [H,derivative_inv (pow_ne_zero _ u.nk)]
  cases m with
  | zero => exact (Nat.lt_irrefl 0 J.pos).elim
  | succ n =>
    have hk := u.nk
    rw [derivative_pow,P,map_neg,map_natCast,Nat.cast_succ,pow_succ]
    field_simp
    <;> ring

variable {J}

theorem Good.reg (hx : J.Good x) : x ∈ w.reg := by
  obtain ⟨a,b,r,hr,rfl⟩ := hx
  exact w.reg.add_mem (w.reg.add_mem (w.const _) (w.reg.mul_mem (w.const _) J.step.regular)) (J.regular hr)

theorem Good.add (hx : J.Good x) (hy : J.Good y) : J.Good (x+y) := by
  obtain ⟨a,b,r,hr,rfl⟩ := hx
  obtain ⟨d,e,s,hs,rfl⟩ := hy
  exact ⟨a+d,b+e,r+s,hr.add w.law hs,by simp only [map_add]; ring⟩

theorem Good.mul (hx : J.Good x) (hy : J.Good y) : J.Good (x*y) := by
  have h₁ := hy.reg
  obtain ⟨a,b,r,hr,rfl⟩ := hx
  obtain ⟨d,e,s,hs,rfl⟩ := hy
  have h₂ := w.reg.add_mem (w.const a) (w.reg.mul_mem (w.const b) J.step.regular)
  refine ⟨a*d,a*e+b*d,_,((J.Hsq (b*e)).add w.law (J.error_mul hr h₁)).add w.law (J.error_mul hs h₂),?_⟩
  simp only [map_add,map_mul]
  ring

theorem Good.pow (hx : J.Good x) (k : ℕ) : J.Good (x^k) := by
  induction k with
  | zero => simpa using J.fixed 1
  | succ k ih => rw [pow_succ]; exact ih.mul hx

theorem Good.div_D (hx : J.Good x) (he : x ∈ u.E) : J.Good (derivative ℂ x/u.P) := by
  obtain ⟨a,b,r,hr,rfl⟩ := hx
  have hf : r ∈ u.E := by
    simpa only [add_sub_cancel_left] using sub_mem he
      (add_mem (C_mem _ a) (mul_mem (C_mem _ b) J.alg))
  have hn := J.punit.1
  have hi : u.P⁻¹ ∈ w.reg := Or.inr (by rw [w.law.inv hn,J.punit.2,neg_zero])
  refine ⟨0,-(m:ℂ)*b,_,J.error_mul (w.D_gt hf hr) hi,?_⟩
  rw [map_add,map_add,derivative_C,derivative_mul,derivative_C,J.H_D,map_mul,map_zero]
  field_simp
  ring

theorem Good.D (hx : J.Good x) (he : x ∈ u.E) (hp : J.Good u.P) : J.Good (derivative ℂ x) := by
  simpa only [mul_div_cancel₀ _ J.punit.1] using hp.mul (hx.div_D he)

end

end QS.ClockCurve.Curve.IntegerJet
