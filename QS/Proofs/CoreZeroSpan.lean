module

public import QS.Proofs.CoreZeroSlots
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

/-! Linear combinations of cylindrical jets with smooth coefficients. A Cartesian derivative
increases the weight by at most two. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


namespace Motion

variable {q : Basis} (m : Motion q)

/-- Smooth linear combinations with a cutoff on differential weight. -/
inductive Span (n : ℕ) : Field → Prop
  | input {f} : f ∈ m.entries n → Span n f
  | sum {f g} : Span n f → Span n g → Span n (f+g)
  | mul {g f} : q.Smooth g → Span n f → Span n (g*f)
  | congr {f g} : Span n f → q.Smooth g → EqOn f g q.U → Span n g

namespace Span

variable {m} {n l : ℕ} {f g : Field} {Z : Vec}

theorem smooth (h : m.Span n f) : q.Smooth f := by
  induction h with
  | input a => exact m.smooth_entry a
  | sum _ _ a b => exact a.add b
  | mul c _ a => exact c.mul a
  | congr _ s _ _ => exact s

theorem higher (h : m.Span n f) (e : n ≤ l) : m.Span l f := by
  induction h with
  | input a =>
    obtain ⟨i,j,k,p,t⟩ := a
    exact .input ⟨i,j,k,p.trans e,t⟩
  | sum _ _ a b => exact a.sum b
  | mul c _ a => exact .mul c a
  | congr _ s e a => exact a.congr s e

theorem sub (h : m.Span n f) (a : m.Span n g) : m.Span n (f-g) := by
  have hg : m.Span n ((fun _ => (-1:ℝ))*g) := .mul contDiffOn_const a
  exact (h.sum hg).congr (h.smooth.sub a.smooth) fun _ _ => by simp [sub_eq_add_neg]

theorem differentiate (sz : q.Smooth Z) (h : m.Span n f)
    (h₀ : ∀ g ∈ m.entries n, m.Span (n+2) (dir Z g)) :
    m.Span (n+2) (dir Z f) := by
  induction h with
  | input a => exact h₀ _ a
  | sum a b u v =>
    exact (u.sum v).congr (q.dir_smooth (a.smooth.add b.smooth) sz)
      fun _ hp => (q.dir_add a.smooth b.smooth _ hp).symm
  | mul c a u =>
    exact ((Span.mul (q.dir_smooth c sz) (a.higher (by omega : n ≤ n+2))).sum
      (.mul c u)).congr (q.dir_smooth (c.mul a.smooth) sz)
        fun _ hp => (q.dir_mul c a.smooth _ hp).symm
  | congr _ s e a => exact a.congr (q.dir_smooth s sz) (q.dir_eq e _)

theorem X (h : m.Span n f) : m.Span (n+2) (dir q.X f) := by
  apply h.differentiate q.sx
  rintro _ ⟨i,j,k,e,p⟩
  have l : wt (i+1) j k ≤ n+2 := by unfold wt at *; omega
  rcases p with rfl | rfl | rfl
  · exact .input ⟨i+1,j,k,l,.inl rfl⟩
  · exact .input ⟨i+1,j,k,l,.inr (.inl rfl)⟩
  · exact .input ⟨i+1,j,k,l,.inr (.inr rfl)⟩

theorem D (h : m.Span n f) : m.Span (n+2) (dir q.D f) := by
  apply h.differentiate q.sd
  rintro g ⟨i,j,k,e,p⟩
  have l : wt i j (k+1) ≤ n+2 := by unfold wt at *; omega
  have s := q.dir_smooth (m.smooth_entry (M := n) (f := g) ⟨i,j,k,e,p⟩) q.sd
  rcases p with rfl | rfl | rfl
  · exact (Span.input ⟨i,j,k+1,l,.inl rfl⟩).congr s (q.djet m.su i j k).symm
  · exact (Span.input ⟨i,j,k+1,l,.inr (.inl rfl)⟩).congr s (q.djet m.sw i j k).symm
  · exact (Span.input ⟨i,j,k+1,l,.inr (.inr rfl)⟩).congr s (q.djet m.sh i j k).symm

theorem Y (h : m.Span n f) : m.Span (n+2) (dir q.Y f) := by
  apply h.differentiate q.sy
  rintro g ⟨i,j,k,e,p⟩
  clear h
  induction i generalizing n g with
  | zero =>
    have l : wt 0 (j+1) k ≤ n+2 := by unfold wt at *; omega
    rcases p with rfl | rfl | rfl
    · exact .input ⟨0,j+1,k,l,.inl rfl⟩
    · exact .input ⟨0,j+1,k,l,.inr (.inl rfl)⟩
    · exact .input ⟨0,j+1,k,l,.inr (.inr rfl)⟩
  | succ i ih =>
    have l : wt i j k ≤ n-2 := by unfold wt at *; omega
    have d : n-2+2=n := by unfold wt at *; omega
    have r : ∃ f, f ∈ m.entries (n-2) ∧ g = dir q.X f ∧
        (f = q.jet m.u i j k ∨ f = q.jet m.w i j k ∨ f = q.jet m.h i j k) := by
      rcases p with rfl | rfl | rfl
      · exact ⟨_,⟨i,j,k,l,.inl rfl⟩,rfl,.inl rfl⟩
      · exact ⟨_,⟨i,j,k,l,.inr (.inl rfl)⟩,rfl,.inr (.inl rfl)⟩
      · exact ⟨_,⟨i,j,k,l,.inr (.inr rfl)⟩,rfl,.inr (.inr rfl)⟩
    obtain ⟨u,hu,rfl,hpu⟩ := r
    have s := m.smooth_entry hu
    have a : m.Span n (dir q.Y u) := by
      have z := ih (g := u) l hpu
      rwa [d] at z
    refine (a.X.sub (a.higher (by omega))).congr
      (q.dir_smooth (q.dir_smooth s q.sx) q.sy) ?_
    intro x hx
    have r := q.commute q.sx q.sy s hx
    rw [Pi.sub_apply]
    unfold dir at r ⊢
    rw [q.xy hx] at r
    linear_combination r

end Span
end Motion

end

end QS.CoreZero.Cylinder
