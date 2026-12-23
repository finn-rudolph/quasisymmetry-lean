module

public import QS.Proofs.CoreZeroQuiet
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The low mode calculation and the weighted induction require only short lists of angular strain
bounds. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section


namespace Table.Rows

variable {p : Table} (r : p.Rows)

structure Limits (M : ℕ) : Prop where
  enough : 5 ≤ M
  odd : ∃ m, M = 2*m + 1
  uD : ∀ i j k, wt i j k < M → Diff (p.u i j k) (p.u i j (k+1))
  wD : ∀ i j k, wt i j k < M → Diff (p.w i j k) (p.w i j (k+1))
  hD : Diff p.h (r.ang 0 0 1)
  startU : Start (p.u 0 0 0)
  startH : Start p.h
  startW : Start (p.w 0 0 0)
  startDW : Start (p.w 0 0 1)
  mh : MeanFree p.h
  mw : ∀ i, wt i 0 0 ≤ M → MeanFree (p.w i 0 0)

structure Cancel (M : ℕ) : Prop where
  quiet : ∀ m, m ≤ M → p.Down m ∨ m ≤ 5 → r.Quiet m
  last : p.a 0 0 0 = 0 → p.c 0 0 0 = 0 →
    ∃ c, r.G 1 2 0 - r.F 0 3 0 = c * p.b 0 0 0 ∧ Diff c 0

variable {r} {M : ℕ}

theorem Limits.DB (h : r.Limits M) (s : r.Quiet 5) :
    Diff (half * p.b 0 0 0) (p.w 0 0 1 + p.w 0 0 3) := by
  have m := h.enough
  have d := (h.uD 0 1 0 (by unfold wt; omega)).add
    ((h.wD 1 0 0 (by unfold wt; omega)).add (h.wD 0 0 0 (by unfold wt; omega)))
  have e := half_diff.mul d
  have hb : p.b 0 0 0 = p.u 0 1 0 + (p.w 1 0 0 + p.w 0 0 0) := by simp [b,add_assoc]
  rw [hb]
  rw [r.yu 0 0 1,r.dxw 0 0 0,(s.qvl 0 0 1 (by decide) (.inr le_rfl)).2.1,
    s.rem 0 0 0 (by decide) (.inr le_rfl) (.inr (by decide)),Nat.cast_zero] at e
  convert e using 1
  apply cancel_two
  rw [zero_mul,zero_add,← mul_assoc (2:Q) half,mul_comm (2:Q) half,half_two]
  ring

theorem closed (h : r.Limits M) (s : r.Cancel M) : p.System M := by
  have q := s.quiet 5 h.enough (.inr le_rfl)
  have e : r.ang 0 0 1 = -p.u 0 0 0 := by
    have z := q.E 0 0 0 (by decide)
    rw [r.ee,add_comm] at z
    exact eq_neg_of_add_eq_zero_left z
  refine ⟨h.enough,h.odd,h.uD,h.wD,e ▸ h.hD,h.startU,h.startH,h.startW,h.startDW,
    h.mh,h.mw,q.radial 0 (by decide) (.inr le_rfl),?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b
    obtain ⟨za,zc⟩ := q.AC a b
    obtain ⟨c,hc,dc⟩ := s.last za zc
    refine ⟨_,c,?_,h.DB q,dc⟩
    apply cancel_two
    rw [q.vertical 0 (by decide) (.inr le_rfl),q.except,hc,mul_left_comm,
      ← mul_assoc (2:Q) half,mul_comm (2:Q) half,half_two,one_mul]
  · intro k le d
    rw [(s.quiet _ le (.inl d)).radial k le_rfl (.inl d),
      (d 0 0 (k+1) (by unfold wt; omega)).1,neg_zero]
  · intro k le d
    have l := s.quiet _ le (.inl d)
    have z := l.vertical k le_rfl (.inl d)
    rw [l.rem 0 2 k (by unfold wt; omega) (.inl d) (.inl d),
      (d 0 0 (k+3) (by unfold wt; omega)).2,zero_add] at z
    apply cancel_two
    rwa [mul_zero]
  · intro i j k le d
    have l := (s.quiet _ le (.inl d)).qvl i j k (by omega) (.inl d)
    rw [r.xu i j k,l.1,(d i j k le_rfl).1,mul_zero,add_zero,add_zero]
  · intro i j k le d
    have l := (s.quiet _ le (.inl d)).qvl i j k (by omega) (.inl d)
    rw [r.yu i j k,l.2.1,add_zero]
  · intro i j k le d
    have l := (s.quiet _ le (.inl d)).qvl i j k (by omega) (.inl d)
    rw [r.yw i j k,l.2.2,(d i j k le_rfl).1,zero_add,add_zero]
  · intro i k le d
    have l := (s.quiet _ le (.inl d)).rem i 0 k (by omega) (.inl d) (.inl d)
    rw [r.dxw i 0 k,l,(d i 0 (k+1) (by unfold wt; omega)).2,mul_zero,zero_add,add_zero]

end Table.Rows

end

end QS.CoreZero.Cylinder
