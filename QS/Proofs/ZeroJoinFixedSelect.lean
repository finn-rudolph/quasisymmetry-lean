module

public import QS.Proofs.ZeroJoinFixedOscillation
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! Selecting extrema on a compact meridional slice.
A marker can be a single complex mode or a tuple. Its vanishing
limiting tangential derivative isolates its limit on the slice. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale

variable {k : Branch}

open Set Filter Topology Metric
open scoped ContDiff

variable {b : Scale k}

private theorem short_arc {x : E3} (hx : x ∈ b.U) :
    ∃ γ : ℝ → E3, γ 0 = x ∧ HasDerivAt γ (b.f.T x) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), b.f.ψ (γ t) = b.f.ψ x ∧ b.f.E (γ t) = b.f.E x := by
  have ht : ContDiffAt ℝ 1 b.f.T x :=
    (b.reg.smooth_T.contDiffAt (b.reg.isOpen.mem_nhds hx)).of_le (by simp)
  obtain ⟨γ,hγ,δ,hδ,hder⟩ := ht.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h₀ : (0:ℝ) ∈ Ioo (0-δ) (0+δ) := ⟨by linarith, by linarith⟩
  have hd := hder 0 h₀
  rw [hγ] at hd
  obtain ⟨l,r,hlr,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds h₀) (hd.continuousAt.preimage_mem_nhds
      (b.reg.isOpen.mem_nhds (show γ 0 ∈ b.U by rwa [hγ]))))
  have hconst {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E3 → F}
      (hs : ContDiffOn ℝ ∞ g b.U) (hz : ∀ y ∈ b.U, fderiv ℝ g y (b.f.T y) = 0)
      (t : ℝ) (ht : t ∈ Ioo l r) : g (γ t) = g x := by
    have hg (s : ℝ) (h : s ∈ Ioo l r) : HasDerivAt (fun u => g (γ u)) 0 s := by
      have he := (b.reg.diff hs (sub h).2).hasFDerivAt.comp_hasDerivAt s (hder s (sub h).1)
      rw [hz _ (sub h).2] at he
      exact he
    exact (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s h => (hg s h).differentiableAt.differentiableWithinAt)
      (fun s h => (hg s h).deriv) ht hlr).trans (congrArg g hγ)
  exact ⟨γ,hγ,hd,eventually_of_mem (isOpen_Ioo.mem_nhds hlr) fun t h =>
    ⟨hconst b.reg.smooth (fun _ hy => b.reg.T_flux hy) t h,
      hconst b.reg.smooth_E (fun _ hy => b.reg.dE_T hy) t h⟩⟩

namespace Pick

variable (p : b.Pick)

/-- The selected points remain on the same meridional slice. -/
def Fiber (q : b.Pick) := ∀ᶠ ε in b.filt,
  b.f.ψ (q.x ε) = b.f.ψ (p.x ε) ∧ b.f.E (q.x ε) = b.f.E (p.x ε)

structure Marker (b : Scale k) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  value : ℝ → E3 → E
  lim : b.Pick → E
  smooth : ∀ ε, ContDiffOn ℝ ∞ (value ε) b.U
  tends : ∀ q : b.Pick, Tendsto (fun ε => value ε (q.x ε)) b.filt (𝓝 (lim q))
  still : ∀ q : b.Pick, Tendsto (fun ε => dir b.f.T (value ε) (q.x ε)) b.filt (𝓝 0)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : Marker b E)
private theorem local_constant {x : E3} (hx : x ∈ interior b.C) :
    ∃ N ∈ 𝓝 x, ∀ q r : b.Pick, p.Fiber q → p.Fiber r →
      q.point ∈ N → r.point ∈ N → m.lim q = m.lim r := by
  obtain ⟨N,hN,ho,hb⟩ := local_bound (E := E) hx
  refine ⟨N,hN,?_⟩
  intro q r hq hr hqn hrn
  let v := m.lim q
  let w := m.lim r
  by_contra hne
  let L := ‖w-v‖ / 8
  have hL : 0 < L := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))) (by norm_num)
  have hs : ∀ᶠ ε in b.filt, ∀ z ∈ b.D ε, ‖dir b.f.T (m.value ε) z‖ ≤ L := by
    apply all_picks
    intro y
    have ht := (m.still y).norm
    rw [norm_zero] at ht
    exact (ht.eventually (gt_mem_nhds hL)).mono fun _ h => le_of_lt h
  have hle : ‖w-v‖ ≤ 4*L := by
    apply le_of_tendsto ((m.tends r).sub (m.tends q)).norm
    filter_upwards [hq,hr,hs,q.mem,q.point_spec.2.eventually (ho.mem_nhds hqn),
      r.point_spec.2.eventually (ho.mem_nhds hrn)] with ε hy hz hε hD hyN hzN
    exact hb ε _ hyN _ hzN hD (hz.1.trans hy.1.symm) (hz.2.trans hy.2.symm)
      _ (m.smooth ε) L hL.le hε
  unfold L at hle hL
  linarith

theorem isolate : ∃ δ > 0, ∀ q : b.Pick, p.Fiber q → dist (m.lim q) (m.lim p) ≤ δ → m.lim q = m.lim p := by
  let K := {z ∈ b.C | b.f.ψ z = b.c}
  have hk : IsCompact K := b.data.slabs.compact.of_isClosed_subset
    ((b.reg.smooth.continuousOn.mono b.data.slabs.inside).preimage_isClosed_of_isClosed
      b.data.slabs.compact.isClosed (isClosed_singleton (x := b.c))) (fun _ hz => hz.1)
  have hin : K ⊆ interior b.C := by
    have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨ε,hε,he⟩ := (hsmall.and b.shrink).exists
    intro z hz
    apply he
    rw [b.slab]
    exact ⟨hz.1, by simp [hz.2, hε.le]⟩
  let P := fun V : Set E3 => ∃ δ > 0, ∀ q : b.Pick, p.Fiber q → q.point ∈ V →
    dist (m.lim q) (m.lim p) ≤ δ → m.lim q = m.lim p
  have ih : P K := by
    refine hk.induction_on (p := P) ⟨1,one_pos,fun _ _ h => False.elim h⟩ ?_ ?_ ?_
    · rintro s t hst ⟨δ,hδ,he⟩
      exact ⟨δ,hδ,fun q h hq => he q h (hst hq)⟩
    · rintro s t ⟨a,ha,he⟩ ⟨d,hd,hf⟩
      exact ⟨min a d,lt_min ha hd,fun q h hq hv =>
        hq.elim (fun hq => he q h hq (le_min_iff.mp hv).1)
          (fun hq => hf q h hq (le_min_iff.mp hv).2)⟩
    · intro z hz
      obtain ⟨N,hN,hn⟩ := p.local_constant m (hin hz)
      refine ⟨N,mem_nhdsWithin_of_mem_nhds hN,?_⟩
      by_cases he : ∃ q : b.Pick, p.Fiber q ∧ q.point ∈ N ∧ m.lim q ≠ m.lim p
      · obtain ⟨q,hq,hqn,hne⟩ := he
        have hd := dist_pos.mpr hne
        refine ⟨_,half_pos hd,fun r hr hrn hv => ?_⟩
        rw [hn r q hr hq hrn hqn] at hv
        exact False.elim ((not_le.mpr (half_lt_self hd)) hv)
      · exact ⟨1,one_pos,fun q hq hqn _ => Classical.byContradiction fun hne => he ⟨q,hq,hqn,hne⟩⟩
  obtain ⟨δ,hδ,hk'⟩ := ih
  refine ⟨δ,hδ,fun q hq hd => ?_⟩
  exact hk' q hq ⟨q.point_spec.1,q.level⟩ hd

/-- Every smooth real test admits critical points on the closed meridional
slices with the same limiting value and at least its original values. -/
theorem critical {r : ℝ → E3 → ℝ} (hr : ∀ ε, ContDiffOn ℝ ∞ (r ε) b.U) :
    ∃ q : b.Pick, p.Fiber q ∧ m.lim q = m.lim p ∧ ∀ᶠ ε in b.filt,
      r ε (p.x ε) ≤ r ε (q.x ε) ∧ dir b.f.T (r ε) (q.x ε) = 0 := by
  obtain ⟨δ,hδ,hsep⟩ := p.isolate m
  let F := fun ε z => ((b.f.ψ z,b.f.E z), m.value ε z)
  let K := fun ε => b.D ε ∩ (F ε) ⁻¹'
    ({(b.f.ψ (p.x ε),b.f.E (p.x ε))} ×ˢ closedBall (m.lim p) δ)
  have hk (ε) : IsCompact (K ε) := by
    have hc : ContinuousOn (F ε) (b.D ε) :=
      (((b.reg.smooth.continuousOn.prodMk b.reg.smooth_E.continuousOn).prodMk
        ((m.smooth ε).continuousOn)).mono (b.sub ε))
    exact (b.compact ε).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed (b.compact ε).isClosed
        (isClosed_singleton.prod isClosed_closedBall)) inter_subset_left
  have hp : ∀ᶠ ε in b.filt, p.x ε ∈ K ε := by
    filter_upwards [p.mem,(m.tends p).eventually (closedBall_mem_nhds (m.lim p) hδ)]
      with ε hx he
    exact ⟨hx,rfl,he⟩
  have hq : ∀ᶠ ε in b.filt, ∃ z ∈ b.D ε, z ∈ K ε ∧ IsMaxOn (r ε) (K ε) z := by
    filter_upwards [hp] with ε hx
    obtain ⟨z,hz,hm⟩ := (hk ε).exists_isMaxOn ⟨_,hx⟩
      ((hr ε).continuousOn.mono (fun _ h => b.sub ε h.1))
    exact ⟨z,hz.1,hz,hm⟩
  obtain ⟨q,hq⟩ := choose_pick hq
  have hmatch : m.lim q = m.lim p := by
    apply hsep
    · exact hq.mono fun ε h => Prod.mk.inj h.1.2.1
    · exact mem_closedBall.mp (isClosed_closedBall.mem_of_tendsto (m.tends q)
        (hq.mono fun _ h => h.1.2.2))
  refine ⟨q,hq.mono (fun _ h => Prod.mk.inj h.1.2.1),hmatch,?_⟩
  have hlim := (m.tends q)
  rw [hmatch] at hlim
  filter_upwards [hp,hq,b.shrink.filter_mono b.small,
    hlim.eventually (ball_mem_nhds (m.lim p) hδ)] with ε hpε ⟨hε,hm⟩ hc hnear
  refine ⟨hm hpε,?_⟩
  have hu := b.sub ε hε.1
  obtain ⟨γ,hγ,hder,he⟩ := short_arc hu
  have ht := hder.continuousAt.tendsto
  rw [hγ] at ht
  have hm' : IsLocalMax (fun t => r ε (γ t)) 0 := by
    have hcont := ((m.smooth ε).continuousOn).continuousAt (b.reg.isOpen.mem_nhds hu)
    filter_upwards [he, ht.eventually (mem_interior_iff_mem_nhds.mp (hc hε.1)),
      (hcont.tendsto.comp ht).eventually (isOpen_ball.mem_nhds hnear)]
      with t hte htc htn
    change r ε (γ t) ≤ r ε (γ 0)
    rw [hγ]
    refine hm ⟨?_,?_,ball_subset_closedBall htn⟩
    · rw [b.slab]
      exact ⟨htc, by rw [hte.1]; exact height_mem hε.1⟩
    · exact (Prod.ext hte.1 hte.2).trans hε.2.1
  have hh := (b.reg.diff (hr ε) hu).hasFDerivAt
  rw [← hγ] at hh
  have hd := hm'.hasDerivAt_eq_zero (hh.comp_hasDerivAt 0 hder)
  rw [hγ] at hd
  exact hd

end Pick
end QS.Meridian.Fixed.Scale
