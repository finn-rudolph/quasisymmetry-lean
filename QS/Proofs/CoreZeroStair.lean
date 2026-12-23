module

public import QS.Proofs.CoreZeroModeKernel
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Weighted induction. A meridional slot costs two angular slots. One extra angular slot controls
the last pure radial derivative by periodicity. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section


abbrev Grid := ℕ → ℕ → ℕ → Q
def wt (i j k : ℕ) := 2*i + 2*j + k

structure Table where
  u : Grid
  w : Grid
  h : Q

namespace Table

variable (p : Table)

def Down (m : ℕ) : Prop :=
  ∀ i j k, wt i j k + 2 ≤ m → p.u i j k = 0 ∧ p.w i j k = 0

def Dies (m : ℕ) : Prop :=
  ∀ i j k, wt i j k ≤ m → p.u i j k = 0 ∧ p.w i j k = 0

structure System (M : ℕ) : Prop where
  enough : 5 ≤ M
  odd : ∃ m, M = 2*m + 1
  uD : ∀ i j k, wt i j k < M → Diff (p.u i j k) (p.u i j (k+1))
  wD : ∀ i j k, wt i j k < M → Diff (p.w i j k) (p.w i j (k+1))
  hD : Diff p.h (-p.u 0 0 0)
  startU : Start (p.u 0 0 0)
  startH : Start p.h
  startW : Start (p.w 0 0 0)
  startDW : Start (p.w 0 0 1)
  mh : MeanFree p.h
  mw : ∀ i, wt i 0 0 ≤ M → MeanFree (p.w i 0 0)
  radial : p.u 0 0 3 = -p.u 0 0 1
  vertical : p.u 0 0 0 = 0 → p.u 0 0 2 = 0 →
    ∃ B c, p.w 0 0 3 + p.w 0 0 5 = c * B ∧ Diff B (p.w 0 0 1 + p.w 0 0 3) ∧ Diff c 0
  uTop : ∀ k, k + 3 ≤ M → p.Down (k+3) → p.u 0 0 (k+3) = 0
  wTop : ∀ k, k + 5 ≤ M → p.Down (k+5) → p.w 0 0 (k+5) = 0
  xu : ∀ i j k, wt i j k + 2 ≤ M → p.Down (wt i j k + 2) →
    p.u (i+1) j k = p.u i j (k+2)
  yu : ∀ i j k, wt i j k + 2 ≤ M → p.Down (wt i j k + 2) →
    p.u i (j+1) k = p.w i j (k+2)
  yw : ∀ i j k, wt i j k + 2 ≤ M → p.Down (wt i j k + 2) →
    p.w i (j+1) k = -p.u i j (k+2)
  dxw : ∀ i k, wt i 0 k + 3 ≤ M → p.Down (wt i 0 k + 3) →
    p.w (i+1) 0 (k+1) = p.w i 0 (k+3)

variable {p} {M : ℕ}

theorem System.base (s : p.System M) :
    p.h = 0 ∧ p.u 0 0 0 = 0 ∧ p.w 0 0 0 = 0 := by
  have m := s.enough
  have d := s.uD 0 0 0 (by unfold wt; omega)
  have e := s.uD 0 0 1 (by unfold wt; omega)
  have k : Diff (p.u 0 0 2) (-p.u 0 0 1) := by
    rw [← s.radial]
    exact s.uD 0 0 2 (by unfold wt; omega)
  obtain ⟨u,h,a⟩ := mode_radial d e k s.hD s.mh s.startU s.startH
  obtain ⟨B,c,eq,db,dc⟩ := s.vertical u (e.from_zero k a)
  have dw (i) (hi : i < 5) := s.wD 0 0 i (by unfold wt; omega)
  have w := mode_vertical (dw 0 (by decide)) (dw 1 (by decide)) (dw 2 (by decide))
    (dw 3 (by decide)) (dw 4 (by decide)) eq db dc (s.mw 0 (by unfold wt; omega))
      s.startW s.startDW
  exact ⟨h,u,w.1⟩

theorem System.pure (s : p.System M) (k) (le : k ≤ M) (d : p.Down k) :
    p.u 0 0 k = 0 ∧ p.w 0 0 k = 0 := by
  have m := s.enough
  have zero (f : ℕ → Q) (e : f 0 = 0) (h : ∀ i, i < 5 → Diff (f i) (f (i+1))) (i)
      (hi : i < 5) : f i = 0 := by
    induction i with
    | zero => exact e
    | succ i ih => exact (h i (by omega)).from_zero (h _ hi) (ih (by omega))
  by_cases hk : k < 5
  · exact ⟨zero _ s.base.2.1 (fun _ _ => s.uD 0 0 _ (by unfold wt; omega)) _ hk,
      zero _ s.base.2.2 (fun _ _ => s.wD 0 0 _ (by unfold wt; omega)) _ hk⟩
  obtain ⟨i,rfl⟩ : ∃ i, k = i+5 := ⟨k-5,by omega⟩
  exact ⟨s.uTop (i+2) le d,s.wTop i le d⟩

theorem System.nonradial (s : p.System M) (i j k : ℕ) (le : wt i j k ≤ M)
    (d : p.Down (wt i j k)) :
    p.u i j k = 0 ∧ (j ≠ 0 ∨ k ≠ 0 ∨ i = 0 → p.w i j k = 0) := by
  have m : ∀ n : ℕ, ∀ i j k, i+j=n → wt i j k ≤ M → p.Down (wt i j k) →
      p.u i j k = 0 ∧ (j ≠ 0 ∨ k ≠ 0 ∨ i = 0 → p.w i j k = 0) := by
    intro n
    induction n with
    | zero =>
      rintro i j k h le d
      obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
      have q := s.pure k (by simpa [wt] using le) (by simpa [wt] using d)
      exact ⟨q.1,fun _ => q.2⟩
    | succ n ih =>
      intro i j k h le d
      cases j with
      | succ j =>
        have hx : wt i (j+1) k = wt i j (k+2) := by unfold wt; omega
        have hy : wt i (j+1) k = wt i j k + 2 := by unfold wt; omega
        have q := ih i j (k+2) (by omega) (hx ▸ le) (hx ▸ d)
        rw [hy] at le d
        rw [s.yu _ _ _ le d,s.yw _ _ _ le d,q.1,q.2 (Or.inr (Or.inl (by omega))),neg_zero]
        exact ⟨rfl,fun _ => rfl⟩
      | zero =>
        cases i with
        | zero => omega
        | succ i =>
          have hx : wt (i+1) 0 k = wt i 0 (k+2) := by unfold wt; omega
          have hy : wt (i+1) 0 k = wt i 0 k + 2 := by unfold wt; omega
          have q := ih i 0 (k+2) (by omega) (hx ▸ le) (hx ▸ d)
          rw [hy] at le d
          refine ⟨(s.xu _ _ _ le d).trans q.1,fun hn => ?_⟩
          cases k with
          | zero => simp at hn
          | succ k =>
            rw [show wt i 0 (k+1)+2 = wt i 0 k + 3 by unfold wt; omega] at le d
            rw [s.dxw _ _ le d]
            exact q.2 (Or.inr (Or.inl (by omega)))
  exact m _ i j k rfl le d

theorem System.vanish (s : p.System M) : p.Dies M := by
  intro i j k le
  generalize e : wt i j k = n
  rw [e] at le
  induction n using Nat.strong_induction_on generalizing i j k with
  | ind n ih =>
    have d : p.Down n := fun a b c h => ih _ (by omega) a b c (by omega) rfl
    have q := s.nonradial i j k (e.symm ▸ le) (e.symm ▸ d)
    refine ⟨q.1,?_⟩
    by_cases h : j ≠ 0 ∨ k ≠ 0 ∨ i = 0
    · exact q.2 h
    push Not at h
    obtain ⟨rfl,rfl,_⟩ := h
    have eq : wt i 0 1 = n+1 := by unfold wt at *; omega
    have l : n+1 ≤ M := by obtain ⟨m,hm⟩ := s.odd; unfold wt at e; omega
    have d' : p.Down (n+1) := fun a b c h => ih _ (by omega) a b c (by omega) rfl
    have z := (s.nonradial i 0 1 (eq.symm ▸ l) (eq.symm ▸ d')).2 (by simp)
    apply (s.mw i (e.symm ▸ le)).kill
    rw [← z]
    exact s.wD _ _ _ (by omega)

end Table

end

end QS.CoreZero.Cylinder
