module

public import QS.Lib.IndependentClockExclusionJetSymbol
public import QS.Lib.IndependentClockExclusionFrame
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! The jet recurrence w_{n+1}=δ w_n+(n+1) V w_n in the order
filtration, with δ = zD. No exact coefficient lift is required. -/

@[expose] public section

namespace QS.ClockExclusion.Parameter

open ActiveClock LaurentSeries TaylorField MomentField

noncomputable section

variable {u : Site} {t : Parameter u} {s : ℚ} {a : ℂ} {x v w : Ser}

def jet (t : Parameter u) (x : Ser) (n : ℕ) := (derivative ℂ)^[n] x * t.z^(n+1)

def initialJet (a : ℂ) : ℕ → ℂ
  | 0 => a
  | n+1 => (n+1:ℂ)*initialJet a n

def changeJet (s : ℚ) (a : ℂ) (v w : Ser) : ℕ → Ser
  | 0 => w
  | n+1 => ((n:Ser)+1-s)*changeJet s a v w n + ((n:Ser)+1)*c (initialJet a n)*v

def jetData (s : ℚ) (a : ℂ) (v w : Ser) (n : ℕ) : DualNumber Ser :=
  ⟨c (initialJet a n),changeJet s a v w n⟩

theorem dzpow (t : Parameter u) (n : ℕ) :
    derivative ℂ (t.z^n) = -(n:Ser)*u.P*t.z^n := by
  induction n with
  | zero => rw [pow_zero,derivative_one,Nat.cast_zero,neg_zero,zero_mul,zero_mul]
  | succ n ih =>
    rw [pow_succ,derivative_mul,ih,t.dz,Nat.cast_succ]
    ring

theorem recur (t : Parameter u) (x : Ser) (n : ℕ) :
    t.jet x (n+1) = t.δ (t.jet x n) + c (n+1:ℂ)*(u.P*t.z*t.jet x n) := by
  unfold jet δ
  rw [derivative_mul,t.dzpow,Function.iterate_succ_apply',pow_succ _ (n+1)]
  simp only [map_add,map_one,map_natCast,Nat.cast_succ]
  ring

theorem jet_mem (t : Parameter u) (hx : x ∈ u.E) (n : ℕ) : t.jet x n ∈ u.E := by
  refine mul_mem ?_ (pow_mem t.mem _)
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact u.regular _ ih

theorem change_mem (a : ℂ) (s : ℚ) (hv : v ∈ u.E) (hw : w ∈ u.E) (n : ℕ) :
    changeJet s a v w n ∈ u.E := by
  have hr : (s:Ser) ∈ u.E := by rw [← map_ratCast c s]; exact C_mem _ _
  induction n with
  | zero => exact hw
  | succ n ih =>
    have he : (n:Ser)+1 ∈ u.E := add_mem (natCast_mem _ n) (one_mem _)
    exact add_mem (mul_mem (sub_mem he hr) ih) (mul_mem (mul_mem he (C_mem _ _)) hv)

theorem jets (hs : t.Step s) (h : t.Var s (u.P*t.z) 1 v) (hx : t.Var s (x*t.z) a w)
    (hm : x ∈ u.E) (hv : v ∈ u.E) (hw : w ∈ u.E) (n : ℕ) :
    t.Symbol s (t.jet x n) (jetData s a v w n) := by
  suffices he : t.Var s (t.jet x n) (initialJet a n) (changeJet s a v w n) from he.symbol
  induction n with
  | zero => simpa only [jet,Function.iterate_zero_apply,Nat.zero_add,pow_one,initialJet,changeJet] using hx
  | succ n ih =>
    have dh := ih.deriv hs (t.jet_mem hm n) (change_mem a s hv hw n)
    have hk := (h.mul ih hs).smul (n+1)
    rw [t.recur]
    convert dh.add hk using 1
    · simp [initialJet]
    simp only [changeJet,map_add,map_neg,map_one,map_natCast,map_ratCast]
    ring

end
end QS.ClockExclusion.Parameter
