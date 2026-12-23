module

public import QS.Proofs.CoreZeroOscillation
public import QS.Proofs.CoreZeroRecords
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
import QS.Proofs.PrimitiveRankZero
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Reduce uniform estimates to one sequence approaching a single point of the core. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


open Metric Background

def Uniform (b : Background) (P : E3 → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝ˢ b.Γ, P z C

theorem escape {b : Background} {P : E3 → ℝ → Prop} (h : ¬ Uniform b P) :
    ∃ x ∈ b.Γ, ∃ z : ℕ → E3, Tendsto z atTop (𝓝 x) ∧
      ∃ c : ℕ → ℝ, Tendsto c atTop atTop ∧ ∀ n, 0 < c n ∧ ¬ P (z n) (c n) := by
  have bad (n : ℕ) : ∃ z ∈ thickening (margin n) b.Γ, ¬ P z (n+1) := by
    by_contra! e
    exact h ⟨n+1,by positivity,(eventually_mem_set.mpr (isOpen_thickening.mem_nhdsSet.mpr
      (self_subset_thickening (margin_pos n) _))).mono e⟩
  choose z hz he using bad
  choose y hy hd using fun n => mem_thickening_iff.mp (hz n)
  obtain ⟨x,hx,φ,up,l⟩ := (PrimitiveRank.isCompact_core b.fill).tendsto_subseq hy
  refine ⟨x,hx,z ∘ φ,?_,fun n => (φ n : ℝ)+1,?_,fun n => ⟨by positivity,he _⟩⟩
  · apply l.congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) _ (margin_zero.comp up.tendsto_atTop)
    exact fun n => by simpa [dist_comm] using (hd (φ n)).le
  · exact tendsto_atTop_mono (f := fun n => (φ n : ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp up.tendsto_atTop)

variable {b : Background} {x : E3} {z : ℕ → E3}

def points (b : Background) (z : ℕ → E3) (v : Index) :=
  (z v.1,b.Φ v.2 (z v.1))

def corePairs (b : Background) : Set Pair := b.Γ ×ˢ b.Γ

theorem pair_mem (hx : x ∈ b.Γ) (l : Tendsto z atTop (𝓝 x))
    {V : Set Pair} (op : IsOpen V) (a : ∀ r ∈ times, (x,b.Φ r x) ∈ V) :
    ∀ᶠ v in sweep, points b z v ∈ V := by
  let f : E3 × ℝ → Pair := fun p => (p.1,b.Φ p.2 p.1)
  have c : ContinuousOn f (b.U ×ˢ univ) :=
    continuousOn_fst.prodMk (b.core.extended.action.smooth.continuousOn.comp
      continuous_swap.continuousOn (fun _ hp => ⟨trivial,hp.1⟩))
  have o := c.isOpen_inter_preimage (b.fill.equilibrium.isOpen.prod isOpen_univ) op
  have inc : {x} ×ˢ times ⊆ (b.U ×ˢ univ) ∩ f ⁻¹' V := by
    rintro ⟨y,t⟩ ⟨rfl : y=x,h⟩
    exact ⟨⟨b.fill.axis.1 hx,trivial⟩,a _ h⟩
  obtain ⟨s,r,os,or',ls,lr,sub⟩ := generalized_tube_lemma isCompact_singleton
    (show IsCompact times from isCompact_Icc) o inc
  apply whole_period.mpr
  filter_upwards [l.eventually (os.mem_nhds (ls (mem_singleton _)))] with n hn t ht
  exact (sub (show (z n,t) ∈ s ×ˢ r from ⟨hn,lr ht⟩)).2

end

end QS.CoreZero.Cylinder
