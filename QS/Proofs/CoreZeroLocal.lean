module

public import QS.Proofs.CoreZeroAbsorb
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthLeaves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local support estimates for a primitive of rank zero. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


variable {b} {W : Set E3} {t C D : ℝ}

theorem near_constants (hw : b.Ready W) (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ ∀ᶠ x in 𝓝ˢ b.Γ, fieldCurvature b.B x ≠ 0 ∧
      b.pairFn x ≤ L ∧ (b.pairFn x)⁻¹ ≤ L ∧
      0 < ‖fderiv ℝ b.X x‖ ∧ ‖fderiv ℝ b.X x‖ ≤ L ∧ ‖fderiv ℝ b.X x‖⁻¹ ≤ L ∧
      (∀ i, ‖fderiv ℝ (fderiv ℝ (b.side i)) x‖ ≤ L) ∧ b.traceFactor C D x ≤ L := by
  have op := b.fill.equilibrium.isOpen
  have ux := b.fill.axis.1
  have ha : ∀ x ∈ b.Γ, ContinuousAt b.pairFn x := fun _ hx => pair_cont (b := b) (ux hx)
  have pa (x) (hx : x ∈ b.Γ) : 0 < b.pairFn x := (hw.within (hw.around hx)).2
  have dx : ∀ x ∈ b.Γ, ContinuousAt (fun y => ‖fderiv ℝ b.X y‖) x :=
    fun _ hx => cont_normD op b.sx (ux hx)
  have hh (i) : ∀ x ∈ b.Γ, ContinuousAt
      (fun y => ‖fderiv ℝ (fderiv ℝ (b.side i)) y‖) x := by
    intro x hx
    have h := ((b.smooth_side i).contDiffAt (op.mem_nhds (ux hx))).fderiv_right
      (m := ∞) (by simp)
    exact (h.fderiv_right (m := 1) (by simp)).continuousAt.norm
  have k : ∀ᶠ y in 𝓝ˢ b.Γ, fieldCurvature b.B y ≠ 0 ∧ 0 < ‖fderiv ℝ b.X y‖ := by
    refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    have c := (ZeroMoment.contDiffOn_fieldCurvature b.fill.equilibrium).continuousOn.continuousAt
      (op.mem_nhds (ux hx))
    exact (c.eventually_ne (norm_pos_iff.mp (b.core.curvature_pos x hx))).and
      ((dx x hx).eventually (lt_mem_nhds (core_X hx)))
  filter_upwards [eventually_ge_atTop 1,b.around_bound ha,
    b.around_bound (f := fun x => (b.pairFn x)⁻¹) (fun x hx => (ha x hx).inv₀ (pa x hx).ne'),
    b.around_bound dx,b.around_bound (f := fun x => ‖fderiv ℝ b.X x‖⁻¹)
      (fun _ hx => (dx _ hx).inv₀ (core_X hx).ne'),b.around_bound (hh true),
    b.around_bound (hh false),b.around_bound (fun _ hx => factor_cont hw hx C D)]
    with L hL h1 h2 h3 h4 h5 h6 h7
  refine ⟨hL,?_⟩
  filter_upwards [k,h1,h2,h3,h4,h5,h6,h7] with y hy a d u l p q r
  exact ⟨hy.1,a,d,hy.2,u,l,by rintro (_ | _); exact q; exact p,r⟩

theorem near_bounds (hw : b.Ready W) (hs : b.SmallFit W) :
    ∃ C, 1 ≤ C ∧ ∀ᶠ x in 𝓝ˢ b.Γ, b.LocalBounds C x := by
  obtain ⟨V,op,inc,sub,C,D,h⟩ := smoothed_error hw hs
  obtain ⟨L,hl,k⟩ := (near_constants hw C D).exists
  have mem : ∀ᶠ x in 𝓝ˢ b.Γ, x ∈ V :=
    eventually_nhdsSet_iff_forall.mpr fun _ hx => op.eventually_mem (inc hx)
  refine ⟨5*L^2,by nlinarith,?_⟩
  filter_upwards [k,mem,b.around_small (zero_lt_one.trans_le hl)] with x hx hv sm
  obtain ⟨hc,au,ad,dx,xu,xd,sd,f⟩ := hx
  have r := hw.within (sub hv)
  exact point_bounds r.1 hl hc r.2 au ad dx xu xd sd sm.1 sm.2
    ((h x hv).trans (mul_le_mul_of_nonneg_right f (by positivity)))

theorem local_layer (hw : b.Ready W) (hs : b.SmallFit W) (hn : b.NoShell t) :
    ∃ u C, u ≤ t ∧ b.Layer u C := by
  obtain ⟨C,hc,h⟩ := near_bounds hw hs
  obtain ⟨V,op,inc,bounds⟩ := eventually_nhdsSet_iff_exists.mp h
  obtain ⟨l,hl,sub⟩ := b.fill.shrinking V op inc
  obtain ⟨r,hr,D,hd,_,sec⟩ := hw.squeeze
  let v := min r t
  have hv : v ∈ b.I := PrimitiveRank.min_mem_of_mem hr hn.label
  have vt : v ≤ t := min_le_right _ _
  have sq : b.Squeeze v D := secant_all hn vt fun q hq hlt ha =>
    sec q hq (hlt.le.trans (min_le_left _ _)) ha
  obtain ⟨w,hw',lt⟩ := b.prev hv
  have luv := (min_le_left w l).trans_lt lt
  exact ⟨min w l,_,luv.le.trans vt,
    bounds_layer (PrimitiveRank.min_mem_of_mem hw' hl) hc luv hd sq b.flat_size
      (fun _ hx => bounds _ (sub (b.solid_inc (min_le_right _ _) hx)))⟩

end

end QS.CoreZero.Background
