module

public import QS.Proofs.CoreZeroSpan
public import QS.Proofs.CoreZeroCoords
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

/-! Smooth change of frame for any finite list of ordinary coordinate derivatives. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


open CoreVariation

def delta (b : Background) (p : Pair) := b.K p.2 - fit b.K p.1 p.2

def deltaPartial (b : Background) (i : Fin 3) (l : List (Fin 3)) : Field :=
  fun p => pds l (comp (b.K - fit b.K p.1) i) p.2

namespace Motion

variable {q : Basis} (m : Motion q) (b : Background)

/-- The three frame directions span every fixed displacement in the second argument.
The fitted velocity has the indicated smooth components. -/
structure Coordinates : Prop where
  inc : corePairs b ⊆ q.U
  sub : ∀ p ∈ q.U, p.2 ∈ b.U
  span : ∀ v : E3, ∃ a d e : Field, q.Smooth a ∧ q.Smooth d ∧ q.Smooth e ∧
    ∀ p ∈ q.U, ((0,v) : Pair) = a p • q.X p + d p • q.Y p + e p • q.D p
  component : ∀ i, m.Span 0 (deltaPartial b i [])

namespace Span

variable {m b} {n : ℕ} {f : Field}

theorem pd (h : m.Span n f) (v : E3) (c : m.Coordinates b) :
    m.Span (n+2) (dir (fun _ => (0,v)) f) := by
  obtain ⟨a,d,e,sa,sd,se,eq⟩ := c.span v
  refine (((Span.mul sa h.X).sum (.mul sd h.Y)).sum (.mul se h.D)).congr
    (q.dir_smooth h.smooth contDiffOn_const) ?_
  intro p hp
  simp only [dir,Pi.add_apply,Pi.mul_apply,eq p hp,map_add,map_smul,smul_eq_mul]

end Span

namespace Coordinates

variable {m b} (h : m.Coordinates b)

include h in
theorem partials (i : Fin 3) (l : List (Fin 3)) :
    m.Span (2*l.length) (deltaPartial b i l) := by
  induction l with
  | nil => exact h.component _
  | cons j l ih =>
    let v : E3 := EuclideanSpace.single j 1
    let f := deltaPartial b i l
    let g := dir (fun _ => ((0,v):Pair)) f
    have p : m.Span (2*l.length + 2) g := ih.pd v h
    have e : EqOn (deltaPartial b i (j::l)) g q.U := by
      rintro ⟨z,x⟩ hx
      have a : HasFDerivAt (fun y => (z,y))
          ((0 : E3 →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ E3)) x :=
        (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
      exact DFunLike.congr_fun ((q.df ih.smooth hx).hasFDerivAt.comp x a).fderiv v
    rw [List.length_cons,mul_add,mul_one]
    exact p.congr (p.smooth.congr e) e.symm

end Coordinates
end Motion

end

end QS.CoreZero.Cylinder
