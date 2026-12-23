module

public import QS.Lib.IndependentClockExclusionBinary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.IntermediateField

/-! If a homogeneous polynomial with nonzero pure p term annihilates
a factor to leading order on every derivative, F must be small.
Otherwise differentiate down to a nonzero constant times a factor. -/

public section

namespace QS.ClockExclusion.Window

open ActiveClock LaurentSeries MomentField TaylorField

variable {w : Window} {n : ℕ} {r : ℚ} {f g z : Ser}

theorem Partial.drop (h : w.Good) (e : w.Factor r z) (k : w.Partial (n+1) f g)
    (ht : w.Small (f*z) ((↑(n+1:ℕ):ℚ)*w.s+r)) :
    w.Small (g*(F w.u.p w.u.h*z)) ((n:ℚ)*w.s+(r+2*w.s)) := by
  obtain ⟨v,hv,hd⟩ := e.drift
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hl := h.ell_g.scalar (natCast_mem _ (n+1))
  unfold Partial at k
  have ha := ((k.error.mul e.bound).mono (show _ ≤ (↑(n+1:ℕ):ℚ)*w.s+r+w.s by push_cast; linarith))
  have hb := ((hd.mul k.bound).mono (show _ ≤ (↑(n+1:ℕ):ℚ)*w.s+r+w.s by linarith))
  have hh := ((ht.deriv.sub ha).sub hb).sub (ht.mul (hl.add hv))
  rw [derivative_mul] at hh
  convert hh.scalar (inv_mem (ofNat_mem _ 2)) using 1 <;> push_cast <;> ring

theorem Good.descend (h : w.Good) (e : w.Factor r z) {q : ℕ → ℂ}
    (hn : q n ≠ 0)
    (ht : w.Small (Window.binary n q w.u.p w.u.h*z) ((n:ℚ)*w.s+r)) :
    Higher w.u.o (F w.u.p w.u.h) (-(2*w.s)) := by
  by_contra hf
  induction n generalizing q r z with
  | zero =>
    simp only [Window.binary,Finset.range_one,Finset.sum_singleton,Nat.sub_zero,pow_zero,mul_one,
      Nat.cast_zero,zero_mul,zero_add] at ht
    have hc : c (q 0) ≠ 0 := HahnSeries.C_ne_zero hn
    apply ht.exact_false (mul_ne_zero hc e.ne)
    rw [w.u.ho.mul _ _ hc e.ne,w.u.unit (C_mem _ _) hc,e.order,zero_add]
  | succ n ih =>
    have ht' := (h.binary n q).drop h e ht
    exact ih (e.next h hf) (q := down q)
      (mul_ne_zero hn (by exact_mod_cast (Nat.succ_ne_zero n))) ht'

end QS.ClockExclusion.Window
