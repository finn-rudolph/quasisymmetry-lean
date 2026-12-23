module

public import QS.Statements.PressureRows
public import QS.Proofs.DiskRadialBasic
public import QS.Lib.RankDiskFrenet
public import QS.Lib.RankDiskFrame
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Regularity, return and selection. As for the rank-one chart in RankDiskAxis,
the fibers give the same shift relation for the derivative of the disk map. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk Filter Topology DiskRadial
open scoped ContDiff

noncomputable section

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk} {c : TransportPairs}

theorem center (hd : IsBoozerDisk U B p d) : (0 : ℝ × ℝ) ∈ d.disk := by
  simpa [BoozerDisk.disk,BoozerDisk.ψ,BoozerDisk.q] using hd.flux_pos

theorem shift_deriv (hd : IsBoozerDisk U B p d) {x : ℝ × ℝ × ℝ} (hx : x ∈ d.domain) :
    fderiv ℝ d.X (x.1 + d.period,x.2) = fderiv ℝ d.X x := by
  have h : (fun y => d.X (y + (d.period,(0:ℝ × ℝ)))) =ᶠ[𝓝 x] d.X := by
    filter_upwards [(isOpen_domain d).mem_nhds hx] with y hy
    have e : y + (d.period,(0:ℝ × ℝ)) = (y.1+d.period,y.2) := by ext <;> simp
    rw [e]
    exact (hd.fibers (y.1+d.period,y.2) ⟨trivial,hy.2⟩ y hy).2 ⟨rfl,1,by push_cast; ring⟩
  have e : (x.1+d.period,x.2) = x + (d.period,(0:ℝ × ℝ)) := by ext <;> simp
  rw [e,← fderiv_comp_add_right,h.fderiv_eq]

theorem tilt_period (hd : IsBoozerDisk U B p d) : Function.Periodic d.tilt d.period := by
  intro l
  rw [BoozerDisk.tilt,BoozerDisk.tilt,BoozerDisk.Xu,BoozerDisk.Xu,
    shift_deriv hd (x := (l,0)) ⟨trivial,center hd⟩,
    binormal_periodic hd.closed_axis.periodic l,curvature_periodic hd.closed_axis.periodic l]

theorem tilt_smooth (hd : IsBoozerDisk U B p d) : ContDiff ℝ ∞ d.tilt := by
  have hD := hd.smooth.fderiv_of_isOpen (isOpen_domain d) (m := ∞) (by simp)
  have hι : ContDiff ℝ ∞ fun l : ℝ => (l,(0 : ℝ × ℝ)) := by fun_prop
  have hu : ContDiff ℝ ∞ fun l => d.Xu (l,0) := by
    rw [← contDiffOn_univ]
    have h1 : ContDiffOn ℝ ∞ (fun l => fderiv ℝ d.X (l,(0:ℝ × ℝ))) Set.univ :=
      hD.comp hι.contDiffOn fun _ _ => ⟨trivial,center hd⟩
    exact h1.clm_apply contDiffOn_const
  exact (hu.inner ℝ (binormal_contDiff hd.smooth_axis hd.curvature_pos)).div
    (curvature_contDiff hd.smooth_axis hd.curvature_pos) fun l => (hd.curvature_pos l).ne'

theorem regular (hd : IsBoozerDisk U B p d) (hs : d.HasRadialSplit c) :
    (d.rowData c).RegularOn Set.univ :=
  ⟨isOpen_univ,hd.n_ne_zero,fun l _ => hd.curvature_pos l,
    (curvature_contDiff hd.smooth_axis hd.curvature_pos).contDiffOn,
    (torsion_contDiff hd.smooth_axis hd.curvature_pos).contDiffOn,
    (tilt_smooth hd).contDiffOn,fun j m _ _ => hs.family.transport j m⟩

theorem compatible (hd : IsBoozerDisk U B p d) (hg : d.InGauge) (hs : d.HasRadialSplit c) :
    (d.rowData c).CompatibleOn Set.univ := by
  have hb : d.profiles.b 0 3 = d.c03 := by
    norm_num [BoozerDisk.profiles,BoozerDisk.jet,BoozerDisk.c03,Nat.factorial]
  refine ⟨hd.g_pos, hb.trans hg.1, ?_⟩
  rcases hs.alternative with h | h
  · exact Or.inl fun j m _ _ => h.2 j m
  obtain ⟨a,b,δ,hab,hδ,_,hw,hm⟩ := h.2
  have he : d.omega =ᶠ[𝓝[Set.Ici 0] (0:ℝ)] fun _ => d.omega 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with x hx hlt
    exact mul_left_cancel₀ hd.g_pos.ne' (hw x ⟨hx,hlt⟩)
  have hz : ∀ n : ℕ, n ≠ 0 → BoozerDisk.fluxCoeff d.omega n = 0 := by
    intro n hn
    rw [BoozerDisk.fluxCoeff, he.iteratedDerivWithin_eq (n := n) rfl,
      iteratedDerivWithin_const,ite_eq_right hn,zero_div]
  exact Or.inr ⟨hz 1 (by decide),hz 2 (by decide),a,b,hab,fun j m _ _ => hm j m⟩

end

end QS.DiskRows
