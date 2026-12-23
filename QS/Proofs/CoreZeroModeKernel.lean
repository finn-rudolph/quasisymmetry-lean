module

public import QS.Proofs.CoreZeroSkewTest
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Eliminate the two fitted value modes and the real cubic coupling. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section


def MeanFree (a : Q) : Prop := ∃ f, Diff f a

theorem MeanFree.kill {a : Q} (h : MeanFree a) (d : Diff a 0) : a = 0 := by
  obtain ⟨_,p⟩ := h
  exact p.constant d.still

theorem Still.null : Still 0 := Diff.zero.still

theorem Diff.from_zero {a b c : Q} (d : Diff a b) (k : Diff b c) (h : a = 0) : b = 0 :=
  (show Still a by rw [h]; exact Still.null).derivative d k

theorem mode_radial {u p q h : Q} (d : Diff u p) (e : Diff p q) (k : Diff q (-p))
    (t : Diff h (-u)) (m : MeanFree h) (s : Start u) (r : Start h) :
    u = 0 ∧ h = 0 ∧ p = 0 := by
  have a : Diff (u+q) 0 := by simpa using d.add k
  have b : Diff (p-h) (u+q) := by simpa [add_comm] using e.sub t
  have z := b.constant a.still
  have c : q = -u := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  rw [c] at e
  have n : Diff (p-h) 0 := by simpa using e.sub t
  obtain ⟨g,dg⟩ := m
  have eq := sub_eq_zero.mp ((d.sub dg).constant n.still)
  rw [← eq] at r
  obtain ⟨x,y⟩ := d.oscillator e s r
  exact ⟨x,eq.symm.trans y,y⟩

theorem mode_vertical {w p q r s t B c : Q} (d : Diff w p) (e : Diff p q) (f : Diff q r)
    (g : Diff r s) (k : Diff s t) (z : r+t = c*B) (db : Diff B (p+r)) (dc : Diff c 0)
    (m : MeanFree w) (sw : Start w) (sp : Start p) :
    w = 0 ∧ p = 0 := by
  have last := f.add k
  rw [z] at last
  have zero := skew_zero dc db (e.add g) last
  rw [zero] at last
  have a := (e.add g).constant last.still
  have dr := e.add g
  rw [a] at dr
  have b := (d.add f).constant dr.still
  obtain ⟨v,hv⟩ := m
  have dz : Diff (w+q) 0 := by simpa [b] using d.add f
  have u := (hv.add e).constant dz.still
  have qu : q = -w := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  rw [qu] at e
  exact d.oscillator e sw sp

end

end QS.CoreZero.Cylinder
