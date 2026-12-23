module

public import QS.Proofs.OpenLineSpread
public import QS.Proofs.AnalyticConstantStrength
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The period (steps C1.1 and C1.2)

Let all field lines be closed. Then every point has a persistent period
(step B4), and the smallest one, `T x`, is a positive analytic function on
the solid with `Φ_{T(x)}(x) = x`, constant on lines.

Persistent periods are closed under limits, also as the time tends to
zero: near time zero the only returns are the trivial ones. So the least
persistent period exists and is bounded below locally. If `T` were not
given near `x₀` by the analytic branch through `T x₀`, smaller persistent
periods at nearby points would converge to a persistent period of `x₀`
below `T x₀`.

By step B3, `dT = -(∫₀^T dτ/F) dp`. So `dT` and `dp` vanish together.
-/

@[expose] public section

namespace QS.Analytic

open Set Filter Topology SmoothFlow OpenLine

variable {U Γ L : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}
    {x : E3} {t : ℝ}

/-- `B = F Y`. -/
theorem B_eq_smul_Y (hn : B x ≠ 0) : B x = F B x • Y B x := by
  rw [Y, smul_smul, mul_inv_cancel₀ (F_pos hn).ne', one_smul]

private theorem reparam (h : IsNestedEquilibrium U Γ B p s) (ha : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) {γ : ℝ → E3}
    (hm : ∀ t, γ t ∈ U) (hd : ∀ t, HasDerivAt γ (B (γ t)) t) :
    ∃ σ : ℝ → ℝ, (∀ t > 0, 0 < σ t) ∧ ∀ t, φ (σ t, γ 0) = γ t := by
  let f (t : ℝ) := F B (γ t)
  let σ (t : ℝ) := ∫ u in (0 : ℝ)..t, f u
  have hp (t) : 0 < f t := F_pos (h.nonzero _ (hm t))
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (F_analytic ha _ (hm t)).continuousAt.comp (hd t).continuousAt
  have hs (t) : HasDerivAt σ (f t) t := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  let g (t : ℝ) := φ (-σ t, γ t)
  have hz (t) : HasDerivAt g 0 t := by
    have H := (hf.analytic (hm t) (-σ t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hs t).neg.prodMk (hd t))
    rw [flow_deriv hf (hm t), B_eq_smul_Y (h.nonzero _ (hm t)), map_smul,
      flow_push hf (hm t)] at H
    simpa [f, neg_smul, Function.comp_def, g] using! H
  refine ⟨σ, fun t ht => intervalIntegral.integral_pos ht hc.continuousOn (fun u _ => (hp u).le)
    ⟨0, left_mem_Icc.mpr ht.le, hp 0⟩, fun t => ?_⟩
  have he := is_const_of_deriv_eq_zero (fun r => (hz r).differentiableAt) (fun r => (hz r).deriv)
    t 0
  have he' : φ (-σ t, γ t) = γ 0 := by simpa [g, σ, hf.zero (hm 0)] using he
  have h' := hf.add (hm t) (σ t) (-σ t)
  rwa [add_neg_cancel, hf.zero (hm t), he', eq_comm] at h'

/-- On a closed field line the flow of `Y` returns, and it reaches every
point of the line. -/
theorem axis_times (h : IsNestedEquilibrium U Γ B p s) (ha : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hL : IsMagneticAxis U L B) (hx : x ∈ L) :
    (∃ t > 0, φ (t,x) = x) ∧ ∀ y ∈ L, ∃ t, φ (t,x) = y := by
  obtain ⟨sub, γ, a, hg, rfl, he⟩ := hL
  obtain ⟨u, rfl⟩ := hx
  have hd (t) : HasDerivAt γ (B (γ t)) t := by
    rw [← he]
    exact (hg.contDiff.differentiable_one t).hasDerivAt
  obtain ⟨σ, hp, hs⟩ := reparam h ha hf (γ := fun r => γ (r+u))
    (fun r => sub ⟨_,rfl⟩) (fun r => (hd (r+u)).comp_add_const r u)
  simp only [zero_add] at hs
  refine ⟨⟨σ a, hp a hg.period_pos, by rw [hs, add_comm, hg.periodic]⟩, ?_⟩
  rintro _ ⟨v,rfl⟩
  exact ⟨σ (v-u), by rw [hs, sub_add_cancel]⟩

private theorem unique_time (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (hn : B x ≠ 0)
    {S : E3 → ℝ} (ha : ContinuousAt S x) (he : ∀ᶠ y in 𝓝 x, φ (S y,y) = y) :
    ∀ᶠ z in 𝓝 (S x,x), Persistent φ z.2 z.1 → S z.2 = z.1 := by
  obtain ⟨T, -, -, ht⟩ := period_candidate hf hx hn he.self_of_nhds
  have he' : ∀ᶠ y in 𝓝 x, T y = S y := by
    filter_upwards [(ha.prodMk_nhds continuousAt_id).eventually ht, he] with y hy hey
    exact hy hey
  filter_upwards [ht, continuousAt_snd.eventually he'] with z hz hez
  exact fun hp => hez.symm.trans (hz hp.returns)

private theorem closed_at (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (hn : B x ≠ 0)
    (ht : 0 ≤ t) (hc : (t,x) ∈ closure {z : ℝ × E3 | Persistent φ z.2 z.1}) :
    Persistent φ x t := by
  rcases ht.eq_or_lt with rfl|ht
  · have H := unique_time hf hx hn (S := fun _ => 0) continuousAt_const
      (Filter.eventually_of_mem (hf.isOpen.mem_nhds hx) fun _ hy => hf.zero hy)
    obtain ⟨z,hz,hp⟩ := mem_closure_iff_nhds.mp hc _ H
    exact False.elim (hp.1.ne (hz hp))
  exact persistent_closed hf hx hn ht hc

/-- The infimum of the persistent periods of `x`. -/
noncomputable def leastTime (φ : ℝ × E3 → E3) (x : E3) : ℝ :=
  sInf {t | Persistent φ x t}

/-- A point with a persistent period has a least one. -/
theorem leastTime_min (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (hn : B x ≠ 0)
    (hp : ∃ t, Persistent φ x t) : IsLeast {t | Persistent φ x t} (leastTime φ x) := by
  have hc : IsClosed {t | Persistent φ x t} := by
    apply isClosed_of_closure_subset
    intro t ht
    apply closed_at hf hx hn
    · exact closure_minimal (s := {r | Persistent φ x r}) (t := Ici (0 : ℝ))
        (fun _ hr => hr.1.le) isClosed_Ici ht
    exact map_mem_closure (f := fun r => (r,x)) (continuous_id.prodMk continuous_const) ht
      (fun r hr => hr)
  exact hc.isLeast_csInf hp ⟨0, fun r hr => hr.1.le⟩

private theorem time_analytic (hf : AnalyticFlow (Y B) U φ) (hn : ∀ y ∈ U, B y ≠ 0)
    (hp : ∀ y ∈ U, ∃ t, Persistent φ y t) :
    AnalyticOnNhd ℝ (leastTime φ) U := by
  intro x hx
  have hm := leastTime_min hf hx (hn _ hx) (hp _ hx)
  obtain ⟨S, ha, he, hs⟩ := Persistent.branch hm.1
  let bad := {z : ℝ × E3 | Persistent φ z.2 z.1 ∧ z.1 < S z.2}
  have sub : Icc (0 : ℝ) (S x + 1) ×ˢ ({x} : Set E3) ⊆ (closure bad)ᶜ := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩ hc
    change y = x at hy
    subst y
    have ht' := closed_at hf hx (hn _ hx) ht.1
      (closure_mono (s := bad) (fun _ hz => hz.1) hc)
    rcases (show S x ≤ t by rw [he]; exact hm.2 ht').eq_or_lt with heq|hlt
    · subst t
      have hu := unique_time hf hx (hn _ hx) ha.continuousAt (hs.mono fun _ hy => hy.returns)
      obtain ⟨z,hz,hb⟩ := mem_closure_iff_nhds.mp hc _ hu
      exact hb.2.ne (hz hb.1).symm
    · have hlt' : ∀ᶠ z in 𝓝 (t,x), S z.2 < z.1 :=
        (ha.continuousAt.comp (x := (t,x)) continuousAt_snd).eventually_lt continuousAt_fst hlt
      obtain ⟨z,hz,hb⟩ := mem_closure_iff_nhds.mp hc _ hlt'
      exact hz.not_ge hb.2.le
  obtain ⟨u,v,-,hv,hu,hxv,hsub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isClosed_closure.isOpen_compl sub
  apply ha.congr
  filter_upwards [hf.isOpen.mem_nhds hx, hs, hv.mem_nhds (hxv (mem_singleton x)),
    ha.continuousAt.eventually (gt_mem_nhds (show S x < S x + 1 by linarith))] with y hy hsy hyv hly
  have hmy := leastTime_min hf hy (hn _ hy) (hp _ hy)
  refine le_antisymm (le_of_not_gt fun hlt => ?_) (hmy.2 hsy)
  exact hsub (a := (leastTime φ y,y)) ⟨hu ⟨(show Persistent φ y _ from hmy.1).1.le, hlt.le.trans hly.le⟩,
    hyv⟩ (subset_closure ⟨hmy.1,hlt⟩)

/-- A period function for the flow of `Y`: an analytic `T > 0` on the solid
with `Φ_{T(x)}(x) = x`. -/
structure Period (B : E3 → E3) (U : Set E3) (φ : ℝ × E3 → E3) (T : E3 → ℝ) : Prop where
  flow : AnalyticFlow (Y B) U φ
  analytic : AnalyticOnNhd ℝ T U
  pos : ∀ x ∈ U, 0 < T x
  returns : ∀ x ∈ U, φ (T x,x) = x

/-- Step C1.1. If all field lines are closed, there are a complete flow of
`Y` and an analytic period function on the solid. -/
theorem period_exists (h : IsNestedEquilibrium U Γ B p s) (ha : AnalyticOnNhd ℝ B U)
    (hc : ∀ x ∈ U, OnClosedLine U B x) : ∃ φ T, Period B U φ T := by
  obtain ⟨φ,hf⟩ := exists_Y_flow h ha
  have hr (x) (hx : x ∈ U) : ∃ t > 0, φ (t,x) = x := by
    obtain ⟨L, hxL, hL⟩ := hc x hx
    exact (axis_times h ha hf hL hxL).1
  obtain ⟨x,hx,t,ht⟩ := persistent_start hf h.nonzero hf.isOpen Subset.rfl (connected_solid h.solid).1 hr
  have hp := persistent_everywhere h ha hf hx ht
  have hm (y) (hy : y ∈ U) : Persistent φ y (leastTime φ y) :=
    (leastTime_min hf hy (h.nonzero y hy) (hp y hy)).1
  exact ⟨φ,leastTime φ,hf,time_analytic hf h.nonzero hp, fun y hy => (hm y hy).1,
    fun y hy => (hm y hy).returns⟩

variable {T : E3 → ℝ}

/-- Step C1.2. The gradient of the period: `dT = -(∫₀^T dτ/F) dp`. -/
theorem Period.deriv (hT : Period B U φ T) (h : IsNestedEquilibrium U Γ B p s)
    (ha : AnalyticOnNhd ℝ B U) (hx : x ∈ U) (v : E3) :
    fderiv ℝ T x v = -(∫ r in (0 : ℝ)..T x, (F B (φ (r,x)))⁻¹) * fderiv ℝ p x v :=
  period_deriv h ha hT.flow hx (hT.analytic _ hx).differentiableAt
    (Filter.eventually_of_mem (hT.flow.isOpen.mem_nhds hx) hT.returns) v

/-- The period is constant on field lines. -/
theorem Period.invariant (hT : Period B U φ T) (h : IsNestedEquilibrium U Γ B p s)
    (ha : AnalyticOnNhd ℝ B U) (hx : x ∈ U) (r : ℝ) : T (φ (r,x)) = T x := by
  apply hT.flow.first_integral hT.analytic.differentiableOn _ hx r
  intro y hy
  rw [hT.deriv h ha hy, Y, map_smul, fderiv_eq_inner_gradient, ← h.equilibrium.balance _ hy,
    inner_cross_self_right, smul_zero, mul_zero]

/-- Where `dT` vanishes on a vector, so does `dp`: the factor `∫₀^T dτ/F` is positive. -/
theorem Period.dp_eq_zero (hT : Period B U φ T) (h : IsNestedEquilibrium U Γ B p s)
    (ha : AnalyticOnNhd ℝ B U) (hx : x ∈ U) {v : E3} (hv : fderiv ℝ T x v = 0) :
    fderiv ℝ p x v = 0 := by
  rw [hT.deriv h ha hx] at hv
  have hc : Continuous (fun r => (F B (φ (r,x)))⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    exact ((F_analytic ha _ (hT.flow.mem hx r)).continuousAt.comp
      (f := fun u => φ (u,x)) (hT.flow.deriv hx r).continuousAt).inv₀ (F_pos (h.nonzero _ (hT.flow.mem hx r))).ne'
  have hp (r : ℝ) := inv_pos.mpr (F_pos (h.nonzero _ (hT.flow.mem hx r)))
  have hp' := intervalIntegral.integral_pos (hT.pos x hx) hc.continuousOn (fun r _ => (hp r).le)
    ⟨0, left_mem_Icc.mpr (hT.pos x hx).le, hp 0⟩
  exact (mul_eq_zero.mp hv).resolve_left (neg_ne_zero.mpr hp'.ne')

end QS.Analytic
