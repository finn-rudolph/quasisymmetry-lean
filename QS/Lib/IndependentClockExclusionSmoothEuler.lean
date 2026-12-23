module

public import QS.Lib.IndependentClockExclusionSmooth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.IntermediateField

/-! If the next derivative of x has negative order s, the next
derivative of zDx has multiplier −(s+n+1). Products with at most n
derivatives on each factor contribute only bounded terms. -/

public section

namespace QS.ClockExclusion.Parameter

open ActiveClock MomentField TaylorField Site

variable {u : Site} (t : Parameter u) {x : Ser} {n : ℕ}

theorem δ_deriv (x : Ser) :
    diff (t.δ x) = t.δ (diff x) + -(u.P*t.z)*diff x := by
  unfold diff δ
  rw [derivative_mul,t.dz]
  ring

theorem smooth_z (hv : u.Smooth n (u.P*t.z)) : u.Smooth (n+1) t.z := by
  apply Smooth.succ _ t.zbound
  rw [diff,t.dz,show -u.P*t.z = -(u.P*t.z) by ring]
  exact hv.neg

theorem δ_bound (hm : x ∈ u.E) (hb : OrdGe u.o x 0) : Higher u.o (t.δ x) 0 := by
  have he := u.principal hm hb (neg_lt_zero.mpr t.ordinary.positive)
    t.ordinary.drift t.ordinary.speed.bound
  rw [Rat.cast_zero,zero_mul,zero_mul,add_zero] at he
  exact (he.mul_ge u.ho t.ge_z).mono (by norm_num)

theorem δ_smooth (hm : x ∈ u.E) (h : u.Smooth n x) (hv : u.Smooth n (u.P*t.z)) :
    u.Smooth n (t.δ x) := by
  induction n generalizing x with
  | zero => exact Smooth.base (t.δ_bound hm h.bound).ge
  | succ n ih =>
    apply Smooth.succ _ (t.δ_bound hm h.bound).ge
    rw [δ_deriv]
    exact (ih (u.regular _ hm) h.deriv hv.prev).add (hv.prev.neg.mul h.deriv)

theorem δ_error (h : u.Smooth n x) (hv : u.Smooth n (u.P*t.z)) :
    OrdGe u.o (nth (n+1) (t.δ x)-t.δ (nth (n+1) x)+
      ((n:Ser)+1)*(u.P*t.z)*nth (n+1) x) 0 := by
  induction n generalizing x with
  | zero =>
    rw [nth_succ,nth_succ,nth_zero,nth_zero,δ_deriv,Nat.cast_zero]
    left
    ring
  | succ n ih =>
    rw [nth_succ (n+1),nth_succ (n+1),δ_deriv,nth_add,show -(u.P*t.z)*diff x = -(u.P*t.z*diff x) by ring,nth_neg,Nat.cast_succ]
    have hh := u.ho.ge_sub (ih h.deriv hv.prev) (hv.prev.product_error h.deriv)
    convert u.ho.ge_sub hh (mul0 (hv _ le_rfl) h.deriv.bound) using 1
    ring

theorem δ_principal {s : ℚ} (hm : x ∈ u.E) (hs : OrdGe u.o x s) :
    Higher u.o (t.δ x + (s:Ser)*x) s := by
  have ht := u.principal hm hs (neg_lt_zero.mpr t.ordinary.positive)
    t.ordinary.drift t.ordinary.speed.bound
  have hz := (ht.mul_ge u.ho t.ge_z).mono (show s ≤ s+ -1+1 by linarith)
  have he := raise (improve t.initial hs) (u.bounded (u.rational s))
  convert hz.sub u.ho he using 1
  unfold δ
  ring

theorem δ_coefficient {s : ℚ} (hs : s < 0)
    (h : u.Smooth n x) (hv : u.Smooth n (u.P*t.z)) (hm : x ∈ u.E)
    (hh : OrdGe u.o (nth (n+1) x) s) :
    Higher u.o (nth (n+1) (t.δ x)+((s+(n:ℚ)+1:ℚ):Ser)*nth (n+1) x) s := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have he := Higher.of_ge (t.δ_error h hv) hs
  have ha := t.δ_principal (nth_mem hm (n+1)) hh
  have hb := raise (improve t.initial hh) (u.bounded (add_mem (natCast_mem _ n) (one_mem _)))
  convert (he.add u.ho ha).sub u.ho hb using 1
  push_cast
  ring

end QS.ClockExclusion.Parameter
