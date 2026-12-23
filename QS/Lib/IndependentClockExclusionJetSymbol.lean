module

public import QS.Lib.IndependentClockExclusionVariation
public import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! A dual number records the leading scalar and a representative
of the first variation at the current test order. Vanishing order
of the actual variable may be strictly larger than the test order. -/

@[expose] public section

namespace QS.ClockExclusion.Parameter

open ActiveClock MomentField TrivSqZeroExt

noncomputable section

variable {u : Site} {t : Parameter u} {s : ℚ} {x y : Ser} {a b : DualNumber Ser}

def Symbol (t : Parameter u) (s : ℚ) (x : Ser) (a : DualNumber Ser) :=
  ∃ r : ℂ, a.fst = c r ∧ t.Var s x r a.snd

theorem Var.symbol {w : Ser} {r : ℂ} (h : t.Var s x r w) :
    t.Symbol s x ⟨c r,w⟩ := ⟨r,rfl,h⟩

theorem Var.symbol_at {w : Ser} {r : ℂ} (h : t.Var s x r w)
    (ha : a.fst = c r) (hb : a.snd = w) : t.Symbol s x a :=
  ⟨r,ha,hb.symm ▸ h⟩

theorem zpow_reg (hs : t.Step s) (n : ℕ) : t.Reg s (t.z^n) := by
  induction n with
  | zero => simpa using scalar t s 1
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul (t.var s) hs.pos.le hs.upper

namespace Symbol

theorem add (h : t.Symbol s x a) (k : t.Symbol s y b) : t.Symbol s (x+y) (a+b) := by
  obtain ⟨r,ha,h⟩ := h
  obtain ⟨q,hb,k⟩ := k
  exact (h.add k).symbol_at (by rw [fst_add,ha,hb,map_add]) (snd_add _ _)

theorem mul (h : t.Symbol s x a) (k : t.Symbol s y b) (hs : t.Step s) :
    t.Symbol s (x*y) (a*b) := by
  obtain ⟨r,ha,h⟩ := h
  obtain ⟨q,hb,k⟩ := k
  exact (h.mul k hs).symbol_at (by rw [fst_mul,ha,hb,map_mul])
    (by rw [DualNumber.snd_mul,ha,hb]; ring)

theorem integer (t : Parameter u) (s : ℚ) (n : ℤ) : t.Symbol s n n := by
  have hh := Var.const t s (n:ℂ)
  rw [map_intCast] at hh
  exact hh.symbol_at (by rw [fst_intCast,map_intCast]) (snd_intCast _)

theorem zero (t : Parameter u) (s : ℚ) : t.Symbol s 0 0 := by simpa using integer t s 0
theorem one (t : Parameter u) (s : ℚ) : t.Symbol s 1 1 := by simpa using integer t s 1

theorem pow (h : t.Symbol s x a) (hs : t.Step s) (n : ℕ) : t.Symbol s (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one _ _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h hs

theorem raise (h : t.Symbol s x a) (hs : t.Step s) {n : ℕ} (hn : 0 < n) :
    t.Symbol s (x*t.z^n) 0 := by
  obtain ⟨r,_,h⟩ := h
  have hh : Higher u.o (t.z^n) 0 := (t.zpos.pow u.ho hn).mono (by simp)
  refine ⟨0,by rw [fst_zero,map_zero],?_,?_,?_⟩
  · rw [map_zero,sub_zero,mul_comm]
    exact improve hh h.bound
  · rw [snd_zero]; exact .zero _
  rw [snd_zero,sub_zero]
  convert (h.rem.mul (zpow_reg hs n) hs.pos.le hs.upper).add (small (improve hh h.size)) using 1
  ring

end Symbol
end
end QS.ClockExclusion.Parameter
