module

public import QS.Proofs.CoreZeroApproaching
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

/-! A finite family of weighted coordinate derivatives, including all three velocity components. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


namespace Motion

variable {q : Basis} (m : Motion q)

def entries (M : ℕ) : Set Field :=
  {f | ∃ i j k, wt i j k ≤ M ∧ (f = q.jet m.u i j k ∨ f = q.jet m.w i j k ∨
    f = q.jet m.h i j k)}

theorem finite (M : ℕ) : (m.entries M).Finite := by
  let d := Iic M ×ˢ (Iic M ×ˢ Iic M)
  have f : d.Finite := (finite_Iic _).prod ((finite_Iic _).prod (finite_Iic _))
  let L (u : Field) (x : ℕ × ℕ × ℕ) := q.jet u x.1 x.2.1 x.2.2
  refine ((f.image (L m.u)).union ((f.image (L m.w)).union (f.image (L m.h)))).subset ?_
  rintro _ ⟨i,j,k,h,e⟩
  have v : (i,j,k) ∈ d := by
    simp only [d,mem_prod,mem_Iic]
    unfold wt at *
    omega
  rcases e with rfl | rfl | rfl
  · exact .inl ⟨_,v,rfl⟩
  · exact .inr (.inl ⟨_,v,rfl⟩)
  · exact .inr (.inr ⟨_,v,rfl⟩)

theorem smooth_entry {M : ℕ} {f} (a : f ∈ m.entries M) : q.Smooth f := by
  obtain ⟨i,j,k,_,rfl|rfl|rfl⟩ := a
  · exact q.smooth m.su _ _ _
  · exact q.smooth m.sw _ _ _
  · exact q.smooth m.sh _ _ _

def readout (b : Background) (M : ℕ) (z : E3) : Set ℝ :=
  {r | ∃ f ∈ m.entries M, ∃ t ∈ times, r = |f (z,b.Φ t z)|}

def peak (b : Background) (M : ℕ) (z : E3) := sSup (m.readout b M z)

def Good (b : Background) (M n : ℕ) := Uniform b fun z C =>
  ∀ t ∈ times, ∀ r ∈ m.readout b M z, r ≤ C * size b.Ψ (b.Φ t z) ^ n

variable {b : Background} {x : E3} {z : ℕ → E3}

theorem inside (inc : corePairs b ⊆ q.U) (hx : x ∈ b.Γ) (l : Tendsto z atTop (𝓝 x)) :
    ∀ᶠ v in sweep, points b z v ∈ q.U := (pairs_tendsto hx l) (q.op.mem_nhdsSet.mpr inc)

theorem bounded (inc : corePairs b ⊆ q.U) (hx : x ∈ b.Γ) (l : Tendsto z atTop (𝓝 x))
    (M : ℕ) :
    ∀ᶠ n in atTop, BddAbove (m.readout b M (z n)) := by
  filter_upwards [whole_period.mp (inside inc hx l),
    l.eventually (b.fill.equilibrium.isOpen.mem_nhds (b.fill.axis.1 hx))] with n hn hu
  have bound : ∀ᶠ C : ℝ in atTop, ∀ f ∈ m.entries M, ∀ t ∈ times,
      |f (z n,b.Φ t (z n))| ≤ C := by
    apply (m.finite M).eventually_all.mpr
    intro f hf
    have e : ContinuousOn (fun t => f (z n,b.Φ t (z n))) times :=
      (m.smooth_entry hf).continuousOn.comp
        (continuousOn_const.prodMk (fun t _ =>
          (b.core.extended.action.velocity _ hu t).continuousAt.continuousWithinAt)) hn
    obtain ⟨C,hC⟩ := (show IsCompact times from isCompact_Icc).exists_bound_of_continuousOn e
    filter_upwards [eventually_ge_atTop C] with u h t ht
    exact (hC t ht).trans h
  obtain ⟨C,h⟩ := bound.exists
  refine ⟨C,?_⟩
  rintro _ ⟨f,hf,t,ht,rfl⟩
  exact h f hf _ ht

end Motion

end

end QS.CoreZero.Cylinder
