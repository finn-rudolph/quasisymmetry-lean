module

public import QS.Proofs.CoreZeroLeibniz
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

/-! The six strain components of a cylindrical velocity perturbation. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


structure Motion (q : Basis) where
  u : Field
  h : Field
  w : Field
  su : q.Smooth u
  sh : q.Smooth h
  sw : q.Smooth w

namespace Motion

variable {q : Basis} (m : Motion q) (t : Track q)

def A := dir q.X m.u + m.u
def B := dir q.Y m.u + (dir q.X m.w + m.w)
def C := dir q.Y m.w
def E := m.u + dir q.D m.h
def F := dir q.X m.h + dir q.D m.u
def G := dir q.Y m.h + dir q.D m.w

theorem sA : q.Smooth m.A := (q.dir_smooth m.su q.sx).add m.su
theorem sB : q.Smooth m.B := (q.dir_smooth m.su q.sy).add ((q.dir_smooth m.sw q.sx).add m.sw)
theorem sC : q.Smooth m.C := q.dir_smooth m.sw q.sy
theorem sE : q.Smooth m.E := m.su.add (q.dir_smooth m.sh q.sd)
theorem sF : q.Smooth m.F := (q.dir_smooth m.sh q.sx).add (q.dir_smooth m.su q.sd)
theorem sG : q.Smooth m.G := (q.dir_smooth m.sh q.sy).add (q.dir_smooth m.sw q.sd)

def table : Table := ⟨t.J m.u,t.J m.w,t.J m.h 0 0 0⟩

theorem Ja (i j k) : t.J m.A i j k = (m.table t).a i j k := by
  rw [A,t.J_add (q.dir_smooth m.su q.sx) m.su,t.J_X m.su]
  simp only [Table.a,table]
  ring

theorem Jb (i j k) : t.J m.B i j k = (m.table t).b i j k := by
  have x : q.Smooth (dir q.X m.w + m.w) := (q.dir_smooth m.sw q.sx).add m.sw
  rw [B,t.J_add (q.dir_smooth m.su q.sy) x,t.J_add (q.dir_smooth m.sw q.sx) m.sw,
    t.J_Y m.su,t.J_X m.sw]
  simp only [Table.b,table]
  ring

theorem Jc (i j k) : t.J m.C i j k = (m.table t).c i j k := t.J_Y m.sw _ _ _

def Free := EqOn (m.A + m.C + m.E) 0 q.U

def rows (tr : m.Free) : (m.table t).Rows where
  ang := t.J m.h
  E := t.J m.E
  F := t.J m.F
  G := t.J m.G
  ang0 := rfl
  trace := by
    intro i j k
    have s : q.Smooth (m.A + m.C) := m.sA.add m.sC
    rw [← m.Ja,← m.Jc,← t.J_add m.sA m.sC,← t.J_add s m.sE,t.J_eq tr,t.J_zero]
  ee := by
    intro i j k
    rw [E,t.J_add m.su (q.dir_smooth m.sh q.sd),t.J_D]
    rfl
  ff := by
    intro i j k
    rw [F,t.J_add (q.dir_smooth m.sh q.sx) (q.dir_smooth m.su q.sd),t.J_X m.sh,t.J_D]
    rfl
  gg := by
    intro i j k
    rw [G,t.J_add (q.dir_smooth m.sh q.sy) (q.dir_smooth m.sw q.sd),t.J_Y m.sh,t.J_D]
    rfl

theorem double (f : Field) (h : q.Smooth f) (i j k) :
    shadow (t.out (f+f) i j k) = 2 * t.J f i j k := by
  rw [two_mul,← t.J_add h h]; rfl

end Motion

end

end QS.CoreZero.Cylinder
