module

public import QS.Proofs.InnerZeroMode
public import QS.Proofs.InnerTrapped
import QS.Proofs.ClosedTransverse
import QS.Lib.Vector3
import QS.Lib.FlowBarrier
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The two cases for a line of the innermost set (steps C4.1 and C4.4)

Let `L` be a field line in the innermost set `G`. All points of `G` are
critical (step C3.3), and each `|c_l|` is constant on `G`.

* Case (i): some `c_l`, `l ≥ 1`, vanishes on `G` with `dc_l ≠ 0` on `L`. Its
  real or imaginary part gives a slice (`zero_slice`).
* Case (ii): otherwise some `c_n`, `n ≥ 1`, has no zero on `G`, since
  `dF ≠ 0` somewhere on `L`. The field `Z` of step C4.3 is defined near `G`,
  has no zero on `L`, and `Z · ∇m` is constant on each boundary leaf of the
  sets `D j`. So `Z` or `-Z` does not point out of `D j` for infinitely
  many `j` (step C2.4), and is trapped in `G`. This gives a slice whose arc
  lies in `G` (`trapped_slice`).

By step C4.5, `G` is one closed field line, and case (i) holds for it with
nonzero Jacobian.
-/

public section

namespace QS.Inner

open Set Filter Topology Analytic JointBoozer SmoothFlow

variable {U Γ G L W C : Set E3} {B Z : E3 → E3} {p s m T : E3 → ℝ} {D : ℕ → Set E3}
    {I : Set ℝ} {c : ℤ → E3 → ℂ} {φ : ℝ × E3 → E3} {x : E3}

private theorem barrier (hm : AnalyticOnNhd ℝ m U) (hf : Filled U m C)
    (hz : AnalyticOnNhd ℝ Z W) (hw : C ⊆ W)
    (hk : ∃ k, ∀ y ∈ frontier C, inner ℝ (Z y) (gradient m y) = k) :
    Traps Z W C ∨ Traps (-Z) W C := by
  obtain ⟨k,hk⟩ := hk
  obtain ⟨a,t,ha,hs⟩ := hf.side
  obtain ⟨V,r,op,hu,hr,he⟩ := hf.regular.level
  have H (Y : E3 → E3) (hy : AnalyticOnNhd ℝ Y W)
      (hin : ∀ z ∈ frontier C, a * inner ℝ (Y z) (gradient m z) ≤ 0) : Traps Y W C := by
    refine traps_of_barrier (fun y hh => (hy y hh).contDiffAt) hf.compact.isClosed hw ?_
    intro z hzc
    have hzV : z ∈ leaf V m r := he ▸ hzc
    have der (y) (h : y ∈ V) :
        fderiv ℝ (fun v => a * (m v - t)) y = a • fderiv ℝ m y := by
      exact (((hm _ (hu h)).differentiableAt.hasFDerivAt.sub_const t).const_mul a).fderiv
    refine ⟨fun y => a * (m y - t), (analyticAt_const.mul
      ((hm _ (hu hzV.1)).sub analyticAt_const)).contDiffAt, ?_, ?_⟩
    · rw [der _ hzV.1]
      apply smul_ne_zero ha
      intro h
      exact hr _ hzV.1 (by rw [gradient, h, map_zero])
    filter_upwards [(hs z hzc).2, op.mem_nhds hzV.1] with y hh hyV
    refine ⟨hh, fun eq => ?_⟩
    have hyt := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left ha)
    have hyc : y ∈ frontier C := he.symm ▸ ⟨hyV,hyt.trans ((hs z hzc).1.symm.trans hzV.2)⟩
    rw [der _ hyV, smul_apply, smul_eq_mul, fderiv_eq_inner_gradient, real_inner_comm]
    exact hin y hyc
  rcases le_total (a*k) 0 with h | h
  · exact .inl (H _ hz (fun z hz' => by rwa [hk _ hz']))
  · refine .inr (H _ (fun y hy => (hz _ hy).neg) fun z hz' => ?_)
    rw [Pi.neg_apply, inner_neg_left, hk _ hz', mul_neg]
    exact neg_nonpos.mpr h

private theorem intersection_trap (g : Core U m G D)
    (h : ∀ᶠ j in atTop, Traps Z W (D j) ∨ Traps (-Z) W (D j)) :
    Traps Z W G ∨ Traps (-Z) W G := by
  have H (Y : E3 → E3) (hy : ∃ᶠ j in atTop, Traps Y W (D j)) : Traps Y W G := by
    intro γ t h0 hd r hr
    rw [g.inter]
    refine mem_iInter.mpr fun i => ?_
    obtain ⟨j,hj,hij⟩ := (hy.and_eventually (eventually_ge_atTop i)).exists
    exact g.anti hij (hj (g.subD _ h0) hd r hr)
  exact (frequently_or_distrib.mp h.frequently).imp (H Z) (H (-Z))

variable (d : ClosedData U Γ B p s I T c) (hm : Inv U Γ s I m) (g : Core U m G D)
include d hm g

private theorem same_zero {l : ℤ} {y : E3} (hx : x ∈ G) (hy : y ∈ G) (hz : c l x = 0) :
    c l y = 0 := by
  have he := core_const d hm g (d.weight l) hx hy
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2) (by simpa [hz] using he.symm))

/-- Step C4.1. If case (i) fails on a line of `G`, some `c_n` with `n ≥ 1` has no zero on `G`. -/
private theorem nonzero_mode (hL : IsMagneticAxis U L B) (hl : L ⊆ G)
    (hc : ∀ y ∈ L, ∀ l, 0 < l → c l y = 0 → fderiv ℝ (c l) y = 0) :
    ∃ n, 0 < n ∧ ∀ z ∈ G, c n z ≠ 0 := by
  by_contra! h
  have flat (z) (hz : z ∈ L) := d.flat z (hL.1 hz)
    (fun _ hf => core_flat d hm g (hl hz) hf) fun l hpos => by
      obtain ⟨y,hy,he⟩ := h l hpos
      exact hc z hz l hpos (same_zero d hm g hy (hl hz) he)
  apply no_straight_axis d.eq d.an hL (fun z hz => (flat z hz).1)
  intro z hz v _
  rw [fderiv_eq_inner_gradient, (show gradient (OpenLine.F B) z = 0 from (flat z hz).2),
    inner_zero_left]

private theorem phase_slice (h : AnalyticFlow B U φ) (hL : IsMagneticAxis U L B)
    (hx : x ∈ G) (hxl : x ∈ L) (hl : L ⊆ G)
    (hc : ∀ y ∈ L, ∀ l, 0 < l → c l y = 0 → fderiv ℝ (c l) y = 0) :
    Slice G L x (Coordinates U Γ B s I G) := by
  obtain ⟨n,hn,hen⟩ := nonzero_mode d hm g hL hl hc
  obtain ⟨Z,hZ,hz,he⟩ := d.transverse _ hL (fun z hz _ hf => core_flat d hm g (hl hz) hf)
    hc n hn (fun z hz => hen z (hl hz))
  let W := {z | z ∈ U ∧ c n z ≠ 0}
  have hw : G ⊆ W := fun z hz => ⟨g.sub hz,hen z hz⟩
  have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun z hz =>
    inter_mem (h.isOpen.mem_nhds hz.1) ((d.coeff n _ hz.1).continuousAt.eventually_ne hz.2)
  have he' : ∀ᶠ j in atTop, Traps Z W (D j) ∨ Traps (-Z) W (D j) := by
    filter_upwards [g.shrink ho hw] with j hj
    refine barrier hm.1 (g.filled j) hZ hj ?_
    have hreg := (g.filled j).regular
    have hne (z) (hz' : z ∈ frontier (D j)) : c n z ≠ 0 :=
      (hj (((g.filled j).compact.isClosed.closure_eq.subset hz'.1))).2
    have hq := regular_qs d hm hreg
    obtain ⟨V,t,op,hu,hr,eq⟩ := hreg.level
    have hF := frame d hm op hu hr
    have hk := hreg.compact
    have hcon := hreg.conn
    rw [eq] at hne hq hk hcon ⊢
    obtain ⟨v,hv,-,hk'⟩ := killed d hu hF hk hcon hq
    exact he _ _ _ hu hF hne v hv (hk' n)
  obtain ⟨hnz,hperp⟩ := hz x hxl
  have hb := d.eq.nonzero x (g.sub hx)
  rcases intersection_trap g he' with htr | htr
  · exact g.trapped_slice h hm.1 (d.tangent _ hm) hL hx hxl ho (fun _ h => h.1)
      (hw hx) hZ htr hb hnz hperp _
  · exact g.trapped_slice h hm.1 (d.tangent _ hm) hL hx hxl ho (fun _ h => h.1)
      (hw hx) (fun z hz => (hZ _ hz).neg) htr hb (neg_ne_zero.mpr hnz)
      (by rw [Pi.neg_apply,inner_neg_right,hperp,neg_zero]) _

/-- Steps C4.1 to C4.5. The innermost set is a single closed field line,
and a pair of Fourier coordinates vanishes on it with nonzero Jacobian. -/
theorem core_axis : IsMagneticAxis U G B ∧ Coordinates U Γ B s I G := by
  obtain ⟨φ,h⟩ := magnetic_flow d.eq d.an
  refine g.single h hm.1 (d.tangent _ hm) (P := fun _ => Coordinates U Γ B s I G) ?_
  intro y hy
  obtain ⟨L,hyl,hL⟩ := d.closed _ (g.sub hy)
  have hl := g.line h hm.1 (d.tangent _ hm) hL hy hyl
  refine ⟨L,hL,hyl,?_⟩
  by_cases hc : ∀ z ∈ L, ∀ l, 0 < l → c l z = 0 → fderiv ℝ (c l) z = 0
  · exact phase_slice d hm g h hL hy hyl hl hc
  push Not at hc
  obtain ⟨z,hz,l,-,he,hne⟩ := hc
  have eq (w) (hw : w ∈ G) := same_zero d hm g (hl hz) hw he
  have hp := d.propagate l L hL z hz he hne y hyl
  let u := fun z => (c l z).re
  let v := fun z => (c l z).im
  have hv (w) (hw : w ∈ G) : u w = 0 ∧ v w = 0 := by simp [u,v,eq w hw]
  by_cases hu : gradient u y ≠ 0
  · exact zero_slice d hm g h hL hy hyl (mode_pair d l) hv hu
  refine zero_slice d hm g h hL hy hyl (mode_pair d l).flip (fun w h => (hv w h).symm) ?_
  intro he'
  apply hp
  refine ContinuousLinearMap.ext fun a => Complex.ext ?_ ?_
  · rw [← (axes (d.coeff l) (g.sub hy) a).1, fderiv_eq_inner_gradient, not_not.mp hu, inner_zero_left]
    simp
  · rw [← (axes (d.coeff l) (g.sub hy) a).2, fderiv_eq_inner_gradient, he', inner_zero_left]
    simp

end QS.Inner
