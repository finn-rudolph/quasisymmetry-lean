module

public import QS.Proofs.CoreZeroLoss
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

/-! Two unconditional powers for the fit from the strain rows and the exact orbit conditions. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


namespace Motion

variable {q : Basis} (m : Motion q) (b : Background)

def Powers (m : Motion q) (b : Background) (g k : Field) : Prop :=
  ∀ M n : ℕ, 5 ≤ M → (∃ j, M=2*j+1) → 1 ≤ n → n ≤ 2 → ∀ a : m.Challenge b M n,
    m.Circuit a.track M ∧ m.Height a.track ∧ MeanFree (a.track.J m.h 0 0 0) ∧
    Tilt (a.track.raw g) a.T ∧ Tilt (a.track.raw k) a.T ∧
    a.track.Order (m.rowF g k) (M+2) (a.S^n) ∧
    a.track.Order (m.rowG g k) (M+2) (a.S^n) ∧
    a.track.Order (m.rowE g k) (M+2) (a.S^n)

structure Laws (g k : Field) : Prop where
  inc : corePairs b ⊆ q.U
  tr : m.Free
  sg : q.Smooth g
  sk : q.Smooth k
  powers : m.Powers b g k

variable {m b} {g k : Field} {M n : ℕ}

theorem Laws.gain (h : m.Laws b g k) (l : 5 ≤ M) (odd : ∃ j, M=2*j+1)
    (pn : 1 ≤ n) (up : n ≤ 2) (prev : m.Prior b M n) : m.Good b M n := by
  by_contra no
  obtain ⟨a⟩ := bad h.inc no
  obtain ⟨c,z,r,x,y,ef,eg,ee⟩ := h.powers _ _ l odd pn up a
  have fade : m.Fades a.track := ⟨c.flU,c.flW,c.flH⟩
  obtain ⟨sa,sb,sc,sf,sg⟩ := fade.strains
  obtain ⟨oa,ob,oc,of',og⟩ := (a.previous prev).strains
  have s : m.Scaled a.track M a.T g k :=
    ⟨h.tr,h.sg,h.sk,x,y,c.szU,c.szW,a.far pn sa oa,a.far pn sb ob,a.far pn sc oc,
      a.far pn sf of',a.far pn sg og,a.negligible_of ef (by omega),
      a.negligible_of eg (by omega),a.negligible_of ee le_rfl⟩
  apply a.impossible
  rintro _ ⟨i,j,k,e,rfl|rfl|rfl⟩
  · exact (shrink s c z r i j k e).1
  · exact (shrink s c z r i j k e).2.1
  · exact (shrink s c z r i j k e).2.2

theorem Laws.square (h : m.Laws b g k) (l : 5 ≤ M) (odd : ∃ j, M=2*j+1) :
    m.Good b M 2 := by
  obtain ⟨j,hj⟩ := odd
  have p := h.gain (M := M+6) (n := 1) (by omega) ⟨j+3,by omega⟩ le_rfl (by decide)
    (.inl rfl)
  exact h.gain l ⟨j,hj⟩ (by decide) le_rfl (.inr p)

end Motion

end

end QS.CoreZero.Cylinder
