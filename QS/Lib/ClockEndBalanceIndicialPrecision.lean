module

public import QS.Lib.ClockEndBalanceIndicialIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integral first jet for the three exceptional branches without a
leading second oscillator. The error bound permits projecting the
integer coefficient in C42, even if later fractional powers occur. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Indicial

open ActiveClock LaurentSeries MomentField IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t : ℂ}

def depth (w : EndPlace u) (s : ℚ) :=
  if s = -1 then -w.o u.k else -3*w.o u.k/2

def Approx (w : EndPlace u) (s : ℚ) (x : Ser) (a : ℂ) :=
  ∃ l : ℂ, Higher w.o (x - (c a+c l*u.k⁻¹)) (depth w s)

structure Precision (w : EndPlace u) (s : ℚ) (t : ℂ) : Prop where
  tilt : Approx w s u.x (EndPlace.rate u (-s))
  speed : Approx w s u.P (EndPlace.rate u (w.index u.k))
  spin : Approx w s (u.Y/u.k) t

namespace Branch

variable (h : Branch w s t)
include h

theorem approx {x : Ser} {d : ℂ} (hx : x ∈ u.E) (hd : AtValue w x d)
    (axis : ∀ {f : Grid w}, Axis f s t 0 0 → f.Has x d 0) :
    Approx w s x d := by
  have hk := h.fast.sign.hk
  obtain ⟨r,hg,l,m,hr⟩ := Grid.prepare hk hx hd
  have he : 2*depth w s ≤ -3*w.o u.k := by unfold depth; split <;> linarith
  have hv : Higher w.o r (depth w s) := by
    by_cases hn : r = 0
    · exact Or.inl hn
    right
    by_contra! hz
    obtain ⟨f,a,b,v,hf,ha,hv,hn⟩ := h.choose hg hn (by linarith)
    have hp : a = 0 ∧ b = 0 := by
      rcases h.fast.sign.sign with hs|hs
      · subst s
        exact ha.positive (by linarith)
      subst s
      rw [depth,ite_eq_left rfl] at hz
      exact ha.negative (lt_of_le_of_ne (hf.trans hz) f.skip)
    obtain ⟨rfl,rfl⟩ := hp
    have ho : f.Has x d v := ⟨l,m,_,hv,by rw [mul_div_cancel₀ _ f.nz]; exact hr⟩
    exact hn ⟨rfl,rfl,ho.unique (axis ha)⟩
  have hm : Higher w.o (c m*u.k⁻¹^2) (depth w s) := by
    have hh := w.law.ge_mul (w.mem.mp (w.const m))
      (OrdGe.of_eq (rfl : w.o (u.k⁻¹^2) = _))
    apply Higher.of_ge hh
    rw [w.law.pow (inv_ne_zero u.nk),w.law.inv u.nk,Nat.cast_ofNat]
    linarith
  refine ⟨l,?_⟩
  rw [hr,add_assoc,add_sub_cancel_left]
  exact hm.add w.law hv

theorem precision : Precision w s t := by
  refine ⟨h.approx u.state.2.2.2.1 h.fast.sign.hx (fun ha => ha.tilt),
    h.approx (div_mem (u.E_closed _ u.state.1) u.state.1) w.speed_near ?_,
    h.approx (div_mem u.state.2.2.2.2.2 u.state.1) h.fast.spin ?_⟩
  · intro f ha
    simpa only [mul_zero] using ha.rate
  intro f ha
  simpa only [mul_zero] using ha.spin

end Branch

end

end QS.ClockCurve.Curve.Rates.Indicial
