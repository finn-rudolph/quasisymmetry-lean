module

public import QS.Proofs.CoreZeroPeaks
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Proofs.CoreActionImplicit
import QS.Lib.SmoothFlowGlobal
import QS.Lib.SmoothFlowProps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A smooth two-variable strip of magnetic trajectories through any prescribed regular point,
with label as first coordinate. The strip can be required to stay in an arbitrary open patch. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

/-- A scalar implicit equation, allowing either sign of the derivative. -/
theorem root_box {O : Set (ℝ × ℝ)} (op : IsOpen O) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) {q t : ℝ} (hp : (q,t) ∈ O) (hr : f (q,t) = 0)
    {d : ℝ} (hd : HasDerivAt (fun s => f (q,s)) d t) (hn : d ≠ 0) :
    ∃ ε > 0, ∃ V : Set ℝ, IsOpen V ∧ q ∈ V ∧ ∃ τ : ℝ → ℝ, ContDiffOn ℝ ∞ τ V ∧
      ∀ v ∈ V, ∀ w ∈ Ioo (t-ε) (t+ε), f (v,w) = 0 → w = τ v := by
  have h := ((hf.contDiffAt (op.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have eq := (h.comp_hasDerivAt t
    ((hasDerivAt_const t q).prodMk (hasDerivAt_id t))).unique hd
  let g := fun p => d * f p
  have hg : ContDiffOn ℝ ∞ g O := contDiffOn_const.mul hf
  have dp : 0 < fderiv ℝ g (q,t) (0,1) := by
    rw [show g = fun p => d * f p from rfl, fderiv_const_mul h.differentiableAt, smul_apply,
      smul_eq_mul]
    change fderiv ℝ f (q,t) (0,1) = d at eq
    rw [eq]
    exact mul_self_pos.mpr hn
  obtain ⟨ε, hε, W, hw, hq, τ, hs, _, uniq, _⟩ :=
    CoreAction.exists_implicit_root op hg hp (by simp [g,hr]) dp
  exact ⟨_, hε, W, hw, hq, τ, hs, fun v hv w hh he => (uniq v hv).2.2 _ hh (by simp [g,he])⟩

variable {b} {x : E3} {V : Set E3}

theorem label_section (hx : x ∈ b.off) :
    ∃ D : Set ℝ, IsOpen D ∧ b.s x ∈ D ∧ ∃ y : ℝ → E3, ContDiffOn ℝ ∞ y D ∧ y (b.s x) = x ∧
      ∀ q ∈ D, y q ∈ b.off ∧ b.s (y q) = q := by
  let n := gradient b.s x
  have hn : n ≠ 0 := b.fill.label.regular _ hx
  let r := fun p : ℝ × ℝ => x + p.2 • n
  let O := r ⁻¹' b.off
  have s : ContDiff ℝ ∞ r := contDiff_const.add (contDiff_snd.smul contDiff_const)
  have op : IsOpen O := b.off_open.preimage s.continuous
  let f := fun p : ℝ × ℝ => b.s (r p) - p.1
  have hf : ContDiffOn ℝ ∞ f O :=
    (b.fill.label.smooth.comp s.contDiffOn (fun _ hy => hy)).sub contDiffOn_fst
  have h0 : r (b.s x, 0) = x := by simp [r]
  have hp : (b.s x, (0 : ℝ)) ∈ O := show r _ ∈ b.off by rwa [h0]
  have h1 : 0 < fderiv ℝ f (b.s x,0) (0,1) := by
    have dt : HasDerivAt (fun t : ℝ => x + t • n) n 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const n).const_add x
    have ds := dif b.off_open b.fill.label.smooth hx
    have hv : HasDerivAt (fun t => f (b.s x,t)) (fderiv ℝ b.s x n) 0 := by
      have dc := (show DifferentiableAt ℝ b.s (x + (0 : ℝ) • n) by simpa).hasFDerivAt
      simpa only [zero_smul, add_zero] using! (dc.comp_hasDerivAt 0 dt).sub_const (b.s x)
    have eq := (((hf.contDiffAt (op.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) (b.s x)).prodMk (hasDerivAt_id (0 : ℝ)))).unique hv
    change fderiv ℝ f (b.s x,0) (0,1) = _ at eq
    rw [eq, fderiv_eq_inner_gradient, show gradient b.s x = n from rfl,
      real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  obtain ⟨ε, _, D, hd, hi, τ, ht, he, hτ, inc⟩ :=
    CoreAction.exists_implicit_root op hf hp (by simp [f,h0]) h1
  exact ⟨D, hd, hi, fun q => r (q,τ q), s.comp_contDiffOn (contDiffOn_id.prodMk ht),
    by simp only [he,h0], fun q hq => ⟨inc _ hq _ (hτ q hq).1, sub_eq_zero.mp (hτ q hq).2.1⟩⟩

theorem label_trajectory {γ : ℝ → E3} {J : Set ℝ} (h : IsMagneticTrajectory b.off b.B J γ)
    {t r : ℝ} (ht : t ∈ J) (hr : r ∈ J) : b.s (γ t) = b.s (γ r) := by
  have dh : ∀ v ∈ J, HasDerivAt (b.s ∘ γ) 0 v := by
    intro v hv
    have d := (dif b.off_open b.fill.label.smooth (h.interior hv)).hasFDerivAt.comp_hasDerivAt v
      ((h.velocity _ hv).hasDerivAt (h.isOpen.mem_nhds hv))
    change HasDerivAt _ (fderiv ℝ b.s (γ v) (b.B (γ v))) v at d
    rw [fderiv_eq_inner_gradient, real_inner_comm, b.fill.label.tangent _ (h.interior hv)] at d
    exact d
  exact h.isOpen.is_const_of_fderiv_eq_zero h.interval.isPreconnected
    (fun v hv => (dh v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => by rw [(dh v hv).hasFDerivAt.fderiv]; ext; simp) ht hr

structure Strip (b : Background) (V : Set E3) where
  D : Set ℝ
  J : Set ℝ
  Y : ℝ × ℝ → E3
  od : IsOpen D
  oj : IsOpen J
  smooth : ContDiffOn ℝ ∞ Y (D ×ˢ J)
  range : ∀ q ∈ D, ∀ t ∈ J, Y (q,t) ∈ V
  traj : ∀ q ∈ D, IsMagneticTrajectory b.off b.B J (fun u => Y (q,u))
  label : ∀ q ∈ D, ∀ t ∈ J, b.s (Y (q,t)) = q

theorem strip (op : IsOpen V) (inc : V ⊆ b.off) (hx : x ∈ V) :
    ∃ H : b.Strip V, b.s x ∈ H.D ∧ 0 ∈ H.J ∧ H.Y (b.s x,0) = x := by
  have hB := b.off_scalar.field_smooth.mono inc
  obtain ⟨ε, he, r, hr, ψ, flow, _⟩ := SmoothFlow.exists_local_flow_contDiff 1 op hB hx
  let J := Ioo (-ε) ε
  have h0 : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr he, he⟩
  have hp := SmoothFlow.contDiffOn_infty_of_isFlow op hB Metric.isOpen_ball h0 flow
  obtain ⟨W, hw, mx, y, sy, yx, sec⟩ := label_section (b := b) (inc hx)
  let D := W ∩ y ⁻¹' Metric.ball x r
  have hd : IsOpen D := sy.continuousOn.isOpen_inter_preimage hw Metric.isOpen_ball
  have hm : b.s x ∈ D := ⟨mx, by simpa only [Set.mem_preimage, yx] using (show x ∈ Metric.ball x r from Metric.mem_ball_self hr)⟩
  let Y := fun p : ℝ × ℝ => ψ (p.2, y p.1)
  have hs : ContDiffOn ℝ ∞ Y (D ×ˢ J) :=
    hp.comp (contDiffOn_snd.prodMk (sy.comp contDiffOn_fst fun _ h => h.1.1)) fun _ h =>
      ⟨h.2,h.1.2⟩
  have inV : ∀ q ∈ D, ∀ t ∈ J, Y (q,t) ∈ V :=
    fun _ hq _ ht => ((flow _ hq.2).2 _ ht).1
  have hg : ∀ q ∈ D, IsMagneticTrajectory b.off b.B J (fun t => Y (q,t)) :=
    fun q hq => ⟨isOpen_Ioo, ordConnected_Ioo, ⟨0,h0⟩, fun _ ht => inc (inV _ hq _ ht),
      fun _ ht => ((flow _ hq.2).2 _ ht).2.hasDerivWithinAt⟩
  have eq : ∀ q ∈ D, ∀ t ∈ J, b.s (Y (q,t)) = q := by
    intro q hq t ht
    exact (label_trajectory (hg _ hq) ht h0).trans ((congrArg b.s (flow _ hq.2).1).trans
      (sec q hq.1).2)
  exact ⟨⟨D,J,Y,hd,isOpen_Ioo,hs,inV,hg,eq⟩,hm,h0,(flow _ hm.2).1.trans yx⟩

end

end QS.CoreZero.Background
