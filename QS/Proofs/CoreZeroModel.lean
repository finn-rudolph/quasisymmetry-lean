module

public import QS.Proofs.CoreZeroWeights
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pass from the three physical angular strain equations to the normalized system. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


namespace Motion

variable {q : Basis} (m : Motion q) (t : Track q)

def rowF (g k : Field) := m.F + g*(m.A+m.A) + k*m.B
def rowG (g k : Field) := m.G + g*m.B + k*(m.C+m.C)
def rowE (g k : Field) := m.E + m.E + g*m.F + k*m.G

def negligible (f : Field) (M : ℕ) := ∀ i j k, wt i j k ≤ M → Small (t.out f i j k)

structure Scaled (M : ℕ) (T : Signal) (g k : Field) : Prop where
  tr : m.Free
  sg : q.Smooth g
  sk : q.Smooth k
  tiltG : Tilt (t.raw g) T
  tiltK : Tilt (t.raw k) T
  us : t.Sized m.u M
  ws : t.Sized m.w M
  highA : t.Far (m.A + m.A) T M
  highB : t.Far m.B T M
  highC : t.Far (m.C + m.C) T M
  highF : t.Far m.F T M
  highG : t.Far m.G T M
  errF : negligible t (m.rowF g k) (M+1)
  errG : negligible t (m.rowG g k) (M+1)
  errE : negligible t (m.rowE g k) (M+2)

namespace Scaled

variable {m t} {M : ℕ} {T : Signal} {g k : Field} (s : m.Scaled t M T g k)

def strain : (m.rows t s.tr).Strain M where
  T := T
  g := t.raw g
  k := t.raw k
  A := t.out (m.A+m.A)
  B := t.out m.B
  C := t.out (m.C+m.C)
  E := t.out (m.E+m.E)
  F := t.out m.F
  G := t.out m.G
  ht := s.tiltG
  kt := s.tiltK
  a i j k := by rw [double t m.A m.sA,m.Ja]
  b := m.Jb t
  c i j k := by rw [double t m.C m.sC,m.Jc]
  e i j k := double t m.E m.sE i j k
  f _ _ _ := rfl
  w _ _ _ := rfl
  ba := ⟨budgetA s.us,fun i j k h => s.highA i j k (by omega)⟩
  bb := ⟨budgetB s.us s.ws,fun i j k h => s.highB i j k (by omega)⟩
  bc := ⟨budgetC s.ws,fun i j k h => s.highC i j k (by omega)⟩
  ff := s.highF
  gg := s.highG
  Frow := t.balance s.sg (m.sA.add m.sA) s.sk m.sB m.sF M s.errF
  Grow := t.balance s.sg m.sB s.sk (m.sC.add m.sC) m.sG M s.errG
  Erow := t.balance s.sg m.sF s.sk m.sG (m.sE.add m.sE) (M+1) s.errE

theorem all (l : (m.rows t s.tr).Limits M) (i j k : ℕ) (e : wt i j k ≤ M) :
    t.J m.u i j k = 0 ∧ t.J m.w i j k = 0 ∧ t.J m.h i j k = 0 := by
  have sys := Table.Rows.closed l (s.strain.cancel l.enough)
  have d := sys.vanish
  have z := (s.strain.cancel l.enough).quiet M le_rfl
    (.inl fun a b c h => d a b c (by omega))
  have zero (i j k) (h : wt i j k ≤ M) : t.J m.u i j k = 0 ∧ t.J m.w i j k = 0 := d i j k h
  refine ⟨(zero i j k e).1,(zero i j k e).2,?_⟩
  cases k with
  | succ k =>
    have ee : t.J m.E i j k = 0 := z.E i j k (by unfold wt at *; omega)
    rw [E,t.J_add m.su (q.dir_smooth m.sh q.sd),t.J_D,
      (zero i j k (by unfold wt at *; omega)).1,zero_add] at ee
    exact ee
  | zero =>
    cases j with
    | succ j =>
      have gg : t.J m.G i j 0 = 0 := (z.FG i j 0 (by unfold wt at *; omega)
        (.inl fun a b c h => d a b c (by omega))).2
      rw [G,t.J_add (q.dir_smooth m.sh q.sy) (q.dir_smooth m.sw q.sd),
        t.J_Y m.sh,t.J_D,(zero i j 1 (by unfold wt at *; omega)).2,add_zero] at gg
      exact gg
    | zero =>
      cases i with
      | zero => exact sys.base.1
      | succ i =>
        have ff : t.J m.F i 0 0 = 0 := (z.FG i 0 0 (by unfold wt at *; omega)
          (.inl fun a b c h => d a b c (by omega))).1
        rw [F,t.J_add (q.dir_smooth m.sh q.sx) (q.dir_smooth m.su q.sd),
          t.J_X m.sh,t.J_D,(zero i 0 1 (by unfold wt at *; omega)).1,
          Nat.cast_zero,zero_mul,sub_zero,add_zero] at ff
        exact ff

end Scaled
end Motion

end

end QS.CoreZero.Cylinder
