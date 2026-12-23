module

public import QS.Proofs.CoreZeroFlowSize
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
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.AngularDefectFlow
public import QS.Proofs.CoreZeroChallenge
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform comparison of the size function along a whole period, with a varying reference phase. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


open Background

theorem smooth_second {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E3} {f : ℝ → E3 → E} (op : IsOpen V)
    (h : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ V)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t => fderiv ℝ (f t)) (univ ×ˢ V) := by
  let L : E3 →L[ℝ] ℝ × E3 := (0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3)
  have o := (isOpen_univ (X := ℝ)).prod op
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry f)) (univ ×ˢ V) := h.fderiv_of_isOpen o (by simp)
  have a := hd.clm_comp (contDiffOn_const (c := L))
  apply a.congr
  rintro ⟨s,x⟩ hp
  have k : HasFDerivAt (fun y : E3 => (s,y)) L x := (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  exact (((h.contDiffAt (o.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp x k).fderiv

variable {b : Background}

theorem phase_bound (b : Background) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝ˢ b.Γ, ∀ s ∈ Icc (-period) period, cost (b.Φ s) x ≤ C := by
  let I := Icc (-period) period
  let f := fun p : ℝ × E3 => cost (b.Φ p.1) p.2
  have op := b.fill.equilibrium.isOpen
  have a := smooth_second op b.core.extended.action.smooth
  have d := smooth_second op a
  have s : ContinuousOn f (univ ×ˢ b.U) :=
    (a.continuousOn.norm.add d.continuousOn.norm).add (a.continuousOn.norm.pow 2)
  have comp : IsCompact I := isCompact_Icc
  have h : I ×ˢ b.Γ ⊆ univ ×ˢ b.U := fun _ hp => ⟨trivial,b.fill.axis.1 hp.2⟩
  obtain ⟨C,hC⟩ := (comp.prod (PrimitiveRank.isCompact_core b.fill)).exists_bound_of_continuousOn
    (s.mono h)
  let L := max C 0 + 1
  have e : I ×ˢ b.Γ ⊆ (univ ×ˢ b.U) ∩ f ⁻¹' Iio L := by
    intro p hp
    exact ⟨h hp,((le_abs_self _).trans (hC p hp)).trans_lt
      ((le_max_left C 0).trans_lt (lt_add_one _))⟩
  obtain ⟨J,V,_,hv,hj,hg,sub⟩ := generalized_tube_lemma comp (PrimitiveRank.isCompact_core b.fill)
    (s.isOpen_inter_preimage (isOpen_univ.prod op) isOpen_Iio) e
  refine ⟨L,by unfold L; positivity,?_⟩
  filter_upwards [hv.mem_nhdsSet.mpr hg] with x hx t ht
  exact le_of_lt (sub (show (t,x) ∈ J ×ˢ V from ⟨hj ht,hx⟩)).2

theorem size_translate {x : E3} (hx : x ∈ b.U) (t : ℝ) :
    size b.Ψ x ≤ cost (b.Φ t) x * size b.Ψ (b.Φ t x) := by
  have a := b.core.extended.action
  have d := b.core.extended.primitive.smooth
  have op := b.fill.equilibrium.isOpen
  apply compare_size (d.contDiffAt (op.mem_nhds (a.mem hx t)))
    ((a.contDiffOn_slice t).contDiffAt (op.mem_nhds hx))
  · filter_upwards [op.mem_nhds hx] with y hy
    exact (PrimitiveRank.primitive_invariant b.fill b.core hy t).symm
  · filter_upwards [op.mem_nhds hx] with y hy
    exact ⟨(d.contDiffAt (op.mem_nhds (a.mem hy t))).differentiableAt (by simp),
      a.differentiableAt_slice op hy t⟩

theorem Near.second {q : Basis} {t : Track q} (h : Near t b) :
    Tendsto (fun v => (t.point v).2) sweep (𝓝ˢ b.Γ) := by
  have e : Tendsto (fun p : Pair => p.2) (𝓝ˢ (corePairs b)) (𝓝ˢ b.Γ) := by
    intro V hV
    apply eventually_nhdsSet_iff_forall.mpr
    intro p hp
    exact (continuousAt_snd (p := p)) (nhds_le_nhdsSet hp.2 hV)
  exact e.comp h.close

namespace Motion.Challenge

variable {q : Basis} {m : Motion q} {M n : ℕ} (a : m.Challenge b M n)

def S : Signal := fun v => size b.Ψ (a.track.point v).2
def T : Signal := fun v => a.H v.1 + a.S v
def power : Signal := fun v => a.track.scale v.1 * (a.S v)^n

theorem sn (v) : 0 ≤ a.S v := size_nonneg _ _

theorem power_small : Small a.power := by
  obtain ⟨C,hc,h⟩ := phase_bound b
  have p : ∀ᶠ v in sweep, ∀ s ∈ Icc (-period) period, cost (b.Φ s) (a.track.point v).2 ≤ C := by
    exact a.near.second.eventually h
  have u : Tendsto (fun v : Index => v.1) sweep atTop := tendsto_fst
  have e := (a.fail.comp u).const_mul (C^n)
  rw [mul_zero] at e
  refine squeeze_zero' ?_ ?_ e
  · filter_upwards [u.eventually a.pos] with v hv
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hv)) (pow_nonneg (a.sn v) _)
  · have op := b.fill.equilibrium.isOpen
    filter_upwards [p,u.eventually a.pos,u.eventually (a.conv.eventually
      (op.mem_nhds (b.fill.axis.1 a.onCore))),(whole_period (p := fun v => v.2 ∈ times)).mpr
        (Eventually.of_forall fun _ _ h => h)] with v hv hp hz ht
    let t := a.phase v.1 - v.2
    have ht' : t ∈ Icc (-period) period := by
      have i := a.ok v.1
      constructor <;> unfold t <;> linarith [i.1,i.2,ht.1,ht.2]
    have le := (size_translate (b := b) (b.core.extended.action.mem hz v.2) t).trans
      (mul_le_mul_of_nonneg_right (hv t ht') (size_nonneg _ _))
    rw [b.core.extended.action.comp_apply hz,show t + v.2 = a.phase v.1 from sub_add_cancel _ _] at le
    have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (a.sn v) le n)
      (inv_nonneg.mpr (le_of_lt hp))
    rw [mul_pow,mul_left_comm] at z
    exact z

end Motion.Challenge

end

end QS.CoreZero.Cylinder
