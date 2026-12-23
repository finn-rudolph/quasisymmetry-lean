module

public import QS.Proofs.CoreZeroEscape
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

/-! Control of signals sampled near the whole core orbit. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


open Background

theorem compact_pairs (b : Background) : IsCompact (corePairs b) :=
  (PrimitiveRank.isCompact_core b.fill).prod (PrimitiveRank.isCompact_core b.fill)

theorem pairs_tendsto {b : Background} {x : E3} {z : ℕ → E3}
    (hx : x ∈ b.Γ) (l : Tendsto z atTop (𝓝 x)) :
    Tendsto (points b z) sweep (𝓝ˢ (corePairs b)) := by
  intro V hV
  obtain ⟨O,op,inc,s⟩ := mem_nhdsSet_iff_exists.mp hV
  exact (pair_mem hx l op (fun t _ => inc ⟨hx,b.core.orbit x hx ▸ mem_range_self t⟩)).mono
    fun _ he => s he

structure Near {q : Basis} (t : Track q) (b : Background) : Prop where
  inc : corePairs b ⊆ q.U
  close : Tendsto t.point sweep (𝓝ˢ (corePairs b))

namespace Near

variable {q : Basis} {t : Track q} {b : Background} (h : Near t b)

include h

theorem eventually {V : Set Pair} (op : IsOpen V) (a : corePairs b ⊆ V) :
    ∀ᶠ v in sweep, t.point v ∈ V := h.close (op.mem_nhdsSet.mpr a)

theorem bounded {f : Field} (c : ∀ p ∈ corePairs b, ContinuousAt f p) :
    Bound (fun v => f (t.point v)) := by
  obtain ⟨L,e⟩ := (compact_pairs b).exists_bound_of_continuousOn
    (f := f) (fun p hp => (c _ hp).continuousWithinAt)
  apply isBigO_iff.mpr
  refine ⟨L+1,?_⟩
  have a : ∀ᶠ p in 𝓝ˢ (corePairs b), ‖f p‖ < L+1 := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro p hp
    exact (c _ hp).norm.eventually (gt_mem_nhds ((e p hp).trans_lt (lt_add_one _)))
  filter_upwards [h.close.eventually a] with v hv
  simpa using hv.le

theorem small {f : Field} (c : ∀ p ∈ corePairs b, ContinuousAt f p)
    (e : ∀ p ∈ corePairs b, f p = 0) : Small (fun v => f (t.point v)) := by
  have l : Tendsto f (𝓝ˢ (corePairs b)) (𝓝 0) := by
    intro V hV
    apply eventually_nhdsSet_iff_forall.mpr
    intro p hp
    exact (c p hp) (by rwa [e _ hp])
  exact l.comp h.close

theorem raw_bound {f : Field} (hf : q.Smooth f) (i j k) :
    Bound (t.raw f i j k) :=
  h.bounded (f := q.jet f i j k) fun _ hp =>
    (q.smooth hf _ _ _).continuousOn.continuousAt (q.op.mem_nhds (h.inc hp))

theorem raw_small {f : Field} (hf : q.Smooth f) (i j k)
    (e : ∀ p ∈ corePairs b, q.jet f i j k p = 0) : Small (t.raw f i j k) :=
  h.small (f := q.jet f i j k) (fun _ hp =>
    (q.smooth hf _ _ _).continuousOn.continuousAt (q.op.mem_nhds (h.inc hp))) e

end Near

end

end QS.CoreZero.Cylinder
