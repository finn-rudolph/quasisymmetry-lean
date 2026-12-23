module

public import QS.Proofs.InnerJacobian
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # The Jacobian does not vanish on the innermost line (step C5.3)

Let `u` vanish on the innermost set `G` with `∇u ≠ 0` at `x ∈ G`, and let
`v(x) = 0`. Take two analytic curves through `x`: an arc `k` on which
`u = 0`, which meets `G` only at `x`, and a curve `a` with `u(a(t)) = t`.
Both leave `G`, so both meet the boundary leaf of `D j` for all large `j`,
on which `|c|` and `j` are constant. Suppose `j(x) = 0`. As `j` is an
invariant, `dj(x) = 0` (step C3.3), so `j = o(t)` on the curve `a`, while
`|c| ≥ |t|` there. On the arc `k`, where `c = iv`, step C5.1 gives
`v' A = v C + j E` with `A(0) ≠ 0`. If the analytic function `v` is not
identically zero on the arc, it has a zero of finite order at `0`, so `v'/v`
has a pole, and the identity forces `|v| < |j|` near `0` where `v ≠ 0`. So
`|c| ≤ |j|` on the arc in all cases. On a common leaf the two estimates
contradict each other.
-/

public section

namespace QS.Inner

open Set Filter Topology Analytic JointBoozer
open scoped ContDiff

/-- The order of a zero, with the denominator cleared. -/
private theorem log_deriv {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    (hn : ¬ ∀ᶠ r in 𝓝 0, f r = 0) :
    ∃ a b : ℝ → ℝ, ContinuousAt a 0 ∧ ContinuousAt b 0 ∧ a 0 ≠ 0 ∧ b 0 = 0 ∧
      ∀ᶠ r in 𝓝 0, f r * a r = deriv f r * b r := by
  obtain ⟨n, g, hg, hg0, he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have eq : f =ᶠ[𝓝 0] fun r => r ^ n * g r := by simpa only [EventuallyEq, sub_zero, smul_eq_mul] using he
  cases n with
  | zero => exact (hg0 (by simpa [h0] using eq.eq_of_nhds.symm)).elim
  | succ n =>
    refine ⟨fun r => (↑(n+1 : ℕ) : ℝ) * g r + r * deriv g r, fun r => r * g r,
      (continuousAt_const.mul hg.continuousAt).add
        (continuousAt_id.mul hg.deriv.continuousAt), continuousAt_id.mul hg.continuousAt,
      by simp [hg0]; positivity, by simp, ?_⟩
    filter_upwards [eq.eventuallyEq_nhds, hg.eventually_analyticAt] with r hr hgr
    have d := ((hasDerivAt_id' r).fun_pow (n+1)).mul hgr.differentiableAt.hasDerivAt
    erw [hr.eq_of_nhds, hr.deriv_eq, d.deriv]
    simp only [Nat.succ_sub_one, pow_succ]
    ring

private theorem pole {f j : ℝ → ℝ} {A C E : ℝ → E3} (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    (hA : ContinuousAt A 0) (hC : ContinuousAt C 0) (hE : ContinuousAt E 0) (ha : A 0 ≠ 0)
    (hd : ∀ᶠ r in 𝓝 0, deriv f r • A r = f r • C r + j r • E r) :
    ∀ᶠ r in 𝓝 0, f r ≠ 0 → |f r| < |j r| := by
  by_cases hn : ∀ᶠ r in 𝓝 0, f r = 0
  · exact hn.mono fun _ hr hne => (hne hr).elim
  obtain ⟨a, b, ca, cb, na, zb, eq⟩ := log_deriv hf h0 hn
  have gt : ‖b 0 • E 0‖ < ‖a 0 • A 0 - b 0 • C 0‖ := by
    simpa [zb] using norm_pos_iff.mpr (smul_ne_zero na ha)
  filter_upwards [hd, eq, (cb.smul hE).norm.eventually_lt
    ((ca.smul hA).sub (cb.smul hC)).norm gt] with r hr he hlt hne
  have key : f r • (a r • A r - b r • C r) = j r • b r • E r := by
    rw [smul_sub, smul_smul, he, mul_comm, ← smul_smul, hr]
    module
  have h := congrArg norm key
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h
  by_contra! hle
  exact (mul_lt_mul_of_pos_left hlt (abs_pos.mpr hne)).not_ge
    (h.le.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))

variable {U Γ G : Set E3} {B : E3 → E3} {p s m u v b T : E3 → ℝ} {D : ℕ → Set E3}
    {I : Set ℝ} {c : ℤ → E3 → ℂ} {x : E3}
    (d : ClosedData U Γ B p s I T c) (q : Pair U Γ B s I u v b)
include d q

/-- On an analytic arc through `x` on which `u = 0`, with `v(x) = 0` and
`∇u(x) ≠ 0`: `|v| < |j|` near `x` wherever `v ≠ 0`. -/
theorem Pair.arc_gt (hx : x ∈ U) (hv : v x = 0) (hu : gradient u x ≠ 0)
    {k : ℝ → E3} (hk : AnalyticAt ℝ k 0) (he : k 0 = x) (hz : ∀ᶠ r in 𝓝 0, u (k r) = 0) :
    ∀ᶠ r in 𝓝 0, v (k r) ≠ 0 → |v (k r)| < |jac B u v (k r)| := by
  let W z := (2 * b z) • cross (gradient v z) (B z)
  have hc : ContinuousAt W x :=
    (continuousAt_const.mul (q.rate.1 x hx).continuousAt).smul (contDiffAt_cross (n := ω)
      (contDiffAt_gradient (q.right x hx).contDiffAt) (d.an x hx).contDiffAt).continuousAt
  have cc {a : E3 → E3} (h : ContinuousAt a x) :
      ContinuousAt (fun r => cross (a (k r)) (deriv k r)) 0 :=
    JointBoozer.continuous_cross.continuousAt.comp (((show ContinuousAt a (k 0) by rwa [he]).comp
      hk.continuousAt).prodMk_nhds hk.deriv.continuousAt)
  have hg : ContinuousAt (gradient u) (k 0) := by
    rw [he]; exact (contDiffAt_gradient (n := ω) (q.left x hx).contDiffAt).continuousAt
  have hva : AnalyticAt ℝ v (k 0) := by rw [he]; exact q.right x hx
  refine pole (A := fun r => -gradient u (k r)) (hva.comp hk) (by simp [he, hv])
    (hg.comp hk.continuousAt).neg (cc hc) (cc (d.an x hx).continuousAt) (by simp [he, hu]) ?_
  have eq : u ∘ k =ᶠ[𝓝 0] fun _ => 0 := hz
  filter_upwards [eq.eventuallyEq_nhds, hk.eventually_analyticAt,
    hk.continuousAt.eventually (d.eq.equilibrium.isOpen.eventually_mem (show k 0 ∈ U by rwa [he]))]
    with r hr hkr hU
  have du := (q.left _ hU).differentiableAt
  have dv := (q.right _ hU).differentiableAt
  have der := hkr.differentiableAt.hasDerivAt
  have hdu := (du.hasFDerivAt.comp_hasDerivAt r der).deriv.symm.trans hr.deriv_eq
  rw [deriv_const'] at hdu
  have hdv := (dv.hasFDerivAt.comp_hasDerivAt r der).deriv
  have eqn : cross (gradient u (k r)) (gradient v (k r)) =
      jac B u v (k r) • B (k r) + v (k r) • W (k r) := by
    have hzero : u (k r) = 0 := hr.eq_of_nhds
    rw [q.decompose hU (d.eq.nonzero _ hU), grad_rad du dv, hzero, mul_zero,
      zero_smul, zero_add, cross_smul_left]
    unfold W
    module
  have hn := cross_cross_eq_left (gradient u (k r)) (gradient v (k r)) (deriv k r)
  rw [← fderiv_eq_inner_gradient, ← fderiv_eq_inner_gradient, hdu, ← hdv, zero_smul, zero_sub,
    eqn, cross_add_left, cross_smul_left, cross_smul_left, add_comm] at hn
  rw [smul_neg]
  exact hn.symm

/-- Step C5.3. If `u` vanishes on `G`, `∇u(x) ≠ 0` and `v(x) = 0` at a point
`x` of `G`, and the arc `u = 0` meets `G` only at `x`, then `j(x) ≠ 0`. -/
theorem Pair.rank (hm : Inv U Γ s I m) (g : Core U m G D) (hx : x ∈ G)
    (hu : gradient u x ≠ 0) (hv : v x = 0)
    (zero : ∀ z ∈ G, u z = 0)
    {k a : ℝ → E3} (hk : AnalyticAt ℝ k 0) (ha : AnalyticAt ℝ a 0)
    (ek : k 0 = x) (ea : a 0 = x)
    (hz : ∀ᶠ r in 𝓝 0, u (k r) = 0)
    (ht : ∀ᶠ t in 𝓝 0, u (a t) = t) (hn : ∀ᶠ r in 𝓝[≠] 0, k r ∉ G) :
    jac B u v x ≠ 0 := by
  intro hj
  have hi := q.jac_inv d
  have hd := (hi.1 (a 0) (by rw [ea]; exact g.sub hx)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    0 ha.differentiableAt.hasDerivAt
  rw [ea, core_flat d hm g hx hi, zero_apply] at hd
  have hsmall : ∀ᶠ t in 𝓝[>] 0, (jac B u v (a t) ^ 2 < rad u v (a t)) ∧ a t ∉ G := by
    filter_upwards [hd.tendsto_slope_zero_right.norm.eventually
      (gt_mem_nhds (show ‖(0 : ℝ)‖ < 1 by simp)), self_mem_nhdsWithin,
      ht.filter_mono nhdsWithin_le_nhds] with t hl hp ht'
    change 0 < t at hp
    simp only [Function.comp_apply, zero_add, ea, hj, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hp] at hl
    have hh := (inv_mul_lt_iff₀ hp).mp hl
    rw [mul_one] at hh
    refine ⟨?_, fun hh => hp.ne ((zero _ hh).symm.trans ht')⟩
    rw [rad, ht']
    exact lt_of_lt_of_le (sq_lt_sq.mpr (by rwa [abs_of_pos hp])) (le_add_of_nonneg_right (sq_nonneg _))
  have hlarge : ∀ᶠ r in 𝓝[>] 0, (rad u v (k r) ≤ jac B u v (k r) ^ 2) ∧ k r ∉ G := by
    filter_upwards [(q.arc_gt d (g.sub hx) hv hu hk ek hz).filter_mono nhdsWithin_le_nhds,
      hz.filter_mono nhdsWithin_le_nhds, hn.filter_mono (nhdsGT_le_nhdsNE _)] with r hr hzr hne
    refine ⟨?_, hne⟩
    rw [rad, hzr, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    by_cases h : v (k r) = 0
    · simp [h, sq_nonneg]
    exact (sq_lt_sq.mpr (hr h)).le
  obtain ⟨j, ⟨t, hlt, hta⟩, r, hle, hrk⟩ := ((g.visit (ea.symm ▸ hx)
    (ha.eventually_analyticAt.mono fun _ hh => hh.continuousAt) hsmall).and
    (g.visit (ek.symm ▸ hx) (hk.eventually_analyticAt.mono fun _ hh => hh.continuousAt) hlarge)).exists
  have eqf {f} (hf : Inv U Γ s I f) :=
    regular_const d hm (g.filled j).regular hf _ hta _ hrk
  rw [eqf hi, eqf q.radius] at hlt
  exact hlt.not_ge hle

end QS.Inner
