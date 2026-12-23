module

public import QS.Proofs.CoreZeroCoordinates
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
import QS.Proofs.PrimitiveRankZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use compactness of the core to bound all coefficients of the change of frame uniformly. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


open Background


def nearTube (b : Background) := (𝓝ˢ b.Γ) ×ˢ 𝓟 times

def sample (b : Background) (v : E3 × ℝ) : Pair := (v.1,b.Φ v.2 v.1)

def weight (b : Background) (v : E3 × ℝ) := size b.Ψ (b.Φ v.2 v.1)^2

theorem approach (b : Background) :
    Tendsto (sample b) (nearTube b) (𝓝ˢ (corePairs b)) := by
  intro V hV
  obtain ⟨O,op,inc,s⟩ := mem_nhdsSet_iff_exists.mp hV
  have c : ContinuousOn (sample b) (b.U ×ˢ univ) :=
    continuousOn_fst.prodMk (b.core.extended.action.smooth.continuousOn.comp
      continuous_swap.continuousOn (fun _ hp => ⟨trivial,hp.1⟩))
  have o := c.isOpen_inter_preimage (b.fill.equilibrium.isOpen.prod isOpen_univ) op
  have e : b.Γ ×ˢ times ⊆ (b.U ×ˢ univ) ∩ sample b ⁻¹' O := by
    rintro ⟨y,t⟩ ⟨hy,_⟩
    exact ⟨⟨b.fill.axis.1 hy,trivial⟩,inc ⟨hy,b.core.orbit y hy ▸ mem_range_self t⟩⟩
  obtain ⟨A,J,ha,_,ls,lr,sub⟩ := generalized_tube_lemma (PrimitiveRank.isCompact_core b.fill)
    (show IsCompact times from isCompact_Icc) o e
  apply eventually_prod_principal_iff.mpr
  filter_upwards [ha.mem_nhdsSet.mpr ls] with x hx t ht
  exact s (sub (show (x,t) ∈ A ×ˢ J from ⟨hx,lr ht⟩)).2

namespace Motion

variable {q : Basis} {m : Motion q} {b : Background} {n : ℕ} {f : Field}

theorem Span.cap (h : m.Span n f) (inc : corePairs b ⊆ q.U) (g : m.Good b n 2) :
    (f ∘ sample b) =O[nearTube b] (weight b) := by
  induction h with
  | @input f hf =>
    obtain ⟨C,_,hC⟩ := g
    apply IsBigO.of_bound C
    apply eventually_prod_principal_iff.mpr
    filter_upwards [hC] with z hz t ht
    rw [Real.norm_of_nonneg (show 0 ≤ weight b (z,t) from sq_nonneg _)]
    exact hz _ ht _ ⟨_,hf,t,ht,rfl⟩
  | sum _ _ a d => exact a.add d
  | @mul a f s _ d =>
    have c : ∀ x ∈ corePairs b, ContinuousAt a x := fun x hx =>
      s.continuousOn.continuousAt (q.op.mem_nhds (inc hx))
    obtain ⟨L,e⟩ := (compact_pairs b).exists_bound_of_continuousOn
      (f := a) (fun p hp => (c _ hp).continuousWithinAt)
    have small : ∀ᶠ p in 𝓝ˢ (corePairs b), ‖a p‖ < L+1 := by
      apply eventually_nhdsSet_iff_forall.mpr
      intro p hp
      exact (c _ hp).norm.eventually (gt_mem_nhds ((e p hp).trans_lt (lt_add_one _)))
    have k : (a ∘ sample b) =O[nearTube b] (fun _ => (1:ℝ)) := by
      apply IsBigO.of_bound (L+1)
      filter_upwards [(approach b).eventually small] with v hv
      simpa using hv.le
    simpa only [one_mul] using! k.mul d
  | congr _ _ e d =>
    apply d.congr' _ (EventuallyEq.refl _ _)
    filter_upwards [(approach b).eventually (eventually_mem_set.mpr
      (q.op.mem_nhdsSet.mpr inc))] with p hp
    exact e hp

end Motion

end

end QS.CoreZero.Cylinder
