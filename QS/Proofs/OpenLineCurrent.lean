module

public import QS.Proofs.OpenLineSpread
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The current is tangent if a line is open (step B5)

Let `G = curl B · ∇s`. Force balance gives `G B = ∇p × ∇s`, which is
divergence-free, so `G` is constant on field lines. Where `G ≠ 0`, the
functions `p` and `s` are independent first integrals, and the points near
`x` with the same values of `p` and `s` lie on one short arc of the line
through `x`. A trajectory that never returns comes back near a limit
point at widely separated times, which is impossible on one short arc. So
`G = 0` on every non-returning trajectory. These exist in every open set
by step B4, so `G = 0` on the regular region. The frame maps of steps A6 to
A9 are then available on every flux surface.
-/

noncomputable section

namespace QS.OpenLine

open Filter Set Topology SmoothFlow
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}
    {x : E3} {t : ℝ}

private def G (B : E3 → E3) (s : E3 → ℝ) (x : E3) := inner ℝ (curl B x) (gradient s x)

private theorem smooth_G (h : IsNestedEquilibrium U Γ B p s) : ContDiffOn ℝ ∞ (G B s) (U \ Γ) :=
  ((contDiffOn_curl h.equilibrium.field_smooth h.equilibrium.isOpen).mono sdiff_subset).inner ℝ
    (contDiffOn_gradient h.label.smooth (Analytic.isOpen_regular h))

private theorem cross_grad (h : IsNestedEquilibrium U Γ B p s) (hx : x ∈ U \ Γ) :
    G B s x • B x = cross (gradient p x) (gradient s x) := by
  rw [← h.equilibrium.balance _ hx.1, cross_cross_eq_left, h.label.tangent _ hx,
    zero_smul, sub_zero]
  rfl

private theorem current_integral (h : IsNestedEquilibrium U Γ B p s)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U \ Γ) (r : ℝ) :
    G B s (φ (r,x)) = G B s x := by
  have hr : AnalyticFlow (Y B) (U \ Γ) φ :=
    ⟨Analytic.isOpen_regular h, fun y hy => hf.field _ hy.1, fun hy => hf.zero hy.1,
      fun {y} hy t => (on_leaf h hf (show y ∈ leaf (U \ Γ) s (s y) from ⟨hy, rfl⟩) t).1,
      fun hy => hf.deriv hy.1⟩
  apply hr.first_integral ((smooth_G h).differentiableOn (by simp)) _ hx r
  intro y hy
  have hU := hf.isOpen.mem_nhds hy.1
  have hV := (Analytic.isOpen_regular h).mem_nhds hy
  have he : (fun z => G B s z • B z) =ᶠ[𝓝 y] fun z => cross (gradient p z) (gradient s z) := by
    filter_upwards [hV] with z hz using cross_grad h hz
  have hd := divergence_congr he
  rw [divergence_smul (((smooth_G h).contDiffAt hV).differentiableAt (by simp))
      ((h.equilibrium.field_smooth.contDiffAt hU).differentiableAt (by simp)),
    h.equilibrium.solenoidal _ hy.1, mul_zero, add_zero,
    divergence_cross
      (((contDiffOn_gradient h.equilibrium.pressure_smooth hf.isOpen).contDiffAt hU).differentiableAt
        (by simp))
      (((contDiffOn_gradient h.label.smooth (Analytic.isOpen_regular h)).contDiffAt hV).differentiableAt (by simp)),
    curl_gradient_eq_zero ((h.equilibrium.pressure_smooth.contDiffAt hU).of_le
      (WithTop.coe_le_coe.mpr le_top)),
    curl_gradient_eq_zero ((h.label.smooth.contDiffAt hV).of_le (WithTop.coe_le_coe.mpr le_top))] at hd
  simp only [inner_zero_right, sub_zero] at hd
  rw [Y, map_smul, hd, smul_zero]

/-- At `G ≠ 0` the linear coordinate in the field direction together with
pressure and label form a chart of the ambient three-space. -/
private theorem independent_pair (h : IsNestedEquilibrium U Γ B p s) (hx : x ∈ U \ Γ)
    (hg : G B s x ≠ 0) :
    ∃ V ∈ 𝓝 x, InjOn (fun z => (inner ℝ (B x) z, p z, s z)) V := by
  let L : E3 →L[ℝ] ℝ := innerSL ℝ (B x)
  let D := L.prod ((fderiv ℝ p x).prod (fderiv ℝ s x))
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h₁ : inner ℝ (B x) v = 0 := congrArg Prod.fst hv
    have h₂ : fderiv ℝ p x v = 0 := congrArg (fun z => z.2.1) hv
    have h₃ : fderiv ℝ s x v = 0 := congrArg (fun z => z.2.2) hv
    rw [fderiv_eq_inner_gradient, real_inner_comm] at h₂ h₃
    have hm := smul_of_inner_eq_zero h₂ h₃
    rw [← cross_grad h hx, inner_smul_right, real_inner_comm, h₁, mul_zero, zero_smul] at hm
    exact (smul_eq_zero.mp hm).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (smul_ne_zero hg (h.nonzero _ hx.1))))
  have hfin : Module.finrank ℝ E3 = Module.finrank ℝ (ℝ × ℝ × ℝ) := by simp
  let e := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hi⟩).toContinuousLinearEquiv
  have hp := h.equilibrium.pressure_smooth.contDiffAt (h.equilibrium.isOpen.mem_nhds hx.1)
  have hs := h.label.smooth.contDiffAt ((Analytic.isOpen_regular h).mem_nhds hx)
  let f (z : E3) := (inner ℝ (B x) z, p z, s z)
  have hd : HasStrictFDerivAt f (e : E3 →L[ℝ] ℝ × ℝ × ℝ) x :=
    L.hasStrictFDerivAt.prodMk ((hp.hasStrictFDerivAt (hp.differentiableAt (by simp)).hasFDerivAt
      (by simp)).prodMk (hs.hasStrictFDerivAt (hs.differentiableAt (by simp)).hasFDerivAt (by simp)))
  let Φ := hd.toOpenPartialHomeomorph f
  exact ⟨Φ.source, Φ.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source, Φ.injOn⟩

private theorem local_orbit (h : IsNestedEquilibrium U Γ B p s)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U \ Γ) (hg : G B s x ≠ 0) :
    ∀ᶠ z in 𝓝 x, p z = p x → s z = s x → ∃ t ∈ Ioo (-1 : ℝ) 1, φ (t,x) = z := by
  obtain ⟨V, hV, hi⟩ := independent_pair h hx hg
  let L : E3 →L[ℝ] ℝ := innerSL ℝ (B x)
  let g (t : ℝ) := L (φ (t,x))
  have hd := hf.deriv hx.1 0
  have ha : AnalyticAt ℝ g 0 :=
    (L.analyticAt _).comp ((hf.analytic hx.1 0).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have h1 : HasDerivAt g 1 0 := by
    have hh := L.hasFDerivAt.comp_hasDerivAt 0 hd
    rw [hf.zero hx.1, Y_eq_frame B s] at hh
    rwa [show L (JointBoozer.frameField B s 1 0 x) = 1 from
      JointBoozer.inner_frameField (h.nonzero x hx.1) 1 0] at hh
  have hm : g '' (Ioo (-1 : ℝ) 1 ∩ {t | φ (t,x) ∈ V}) ∈ 𝓝 (L x) := by
    have he := ha.hasStrictDerivAt.map_nhds_eq (show deriv g 0 ≠ 0 by rw [h1.deriv]; simp)
    rw [show g 0 = L x by simp [g, hf.zero hx.1]] at he
    rw [← he]
    exact image_mem_map (inter_mem (Ioo_mem_nhds (by norm_num) one_pos)
      (hd.continuousAt.preimage_mem_nhds (by rwa [hf.zero hx.1])))
  filter_upwards [hV, L.continuous.continuousAt.preimage_mem_nhds hm] with z hz hmz
  intro hp hs
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := hmz
  have hl := on_leaf h hf (show x ∈ leaf (U \ Γ) s (s x) from ⟨hx, rfl⟩) t
  exact ⟨t, ht, hi ht' hz (Prod.ext he (Prod.ext ((pressure_invariant h hf hx.1 t).trans hp.symm)
    (hl.2.trans hs.symm)))⟩

/-- A curve that has `y` as a limit point as time tends to infinity is
near `y` at two times more than two units apart. -/
public theorem two_visits {γ : ℝ → E3} {y : E3} (hc : MapClusterPt y atTop γ)
    {P : E3 → Prop} (hp : ∀ᶠ z in 𝓝 y, P z) :
    ∃ r t : ℝ, r + 2 < t ∧ P (γ r) ∧ P (γ t) := by
  obtain ⟨r, hr⟩ := (hc.frequently hp).exists
  obtain ⟨t, ht, hrt⟩ := ((hc.frequently hp).and_eventually (eventually_gt_atTop (r + 2))).exists
  exact ⟨r, t, hrt, hr, ht⟩

/-- On a trajectory that never returns, `curl B · ∇s = 0`. -/
private theorem current_on_injective (h : IsNestedEquilibrium U Γ B p s)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U \ Γ)
    (hi : Function.Injective (fun t => φ (t,x))) : G B s x = 0 := by
  by_contra hn
  let γ (r : ℝ) := φ (r,x)
  have hc := h.label.compact _ ⟨x, hx, rfl⟩
  have hm (r) := on_leaf h hf (show x ∈ leaf (U \ Γ) s (s x) from ⟨hx, rfl⟩) r
  obtain ⟨y, hy, hcy⟩ := hc.exists_mapClusterPt (u := γ) (f := atTop)
    (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall hm)))
  have he : G B s y = G B s x := by
    by_contra hne
    obtain ⟨t, ht⟩ := (hcy.frequently
      (((smooth_G h).contDiffAt ((Analytic.isOpen_regular h).mem_nhds hy.1)).continuousAt.eventually_ne hne)).exists
    exact ht (current_integral h hf hx t)
  have hp : p y = p x := by
    by_contra hne
    obtain ⟨t, ht⟩ := (hcy.frequently ((h.equilibrium.pressure_smooth.contDiffAt
      (hf.isOpen.mem_nhds hy.1.1)).continuousAt.eventually_ne hne)).exists
    exact ht (pressure_invariant h hf hx.1 t)
  obtain ⟨r,t,hrt,hr,ht⟩ := two_visits hcy (local_orbit h hf hy.1 (he.trans_ne hn))
  obtain ⟨a, ha, e₁⟩ := hr ((pressure_invariant h hf hx.1 r).trans hp.symm)
    ((hm r).2.trans hy.2.symm)
  obtain ⟨b, hb, e₂⟩ := ht ((pressure_invariant h hf hx.1 t).trans hp.symm)
    ((hm t).2.trans hy.2.symm)
  have eq : φ (b+r,x) = φ (a+t,x) := by
    rw [hf.add hx.1, hf.add hx.1, ← show φ (a,y) = φ (r,x) from e₁,
      ← show φ (b,y) = φ (t,x) from e₂, ← hf.add hy.1.1, ← hf.add hy.1.1, add_comm b a]
  linarith [show b + r = a + t from hi eq, ha.1, hb.2]

/-- Step B5. If some field line is not closed, the current is tangent to
every flux surface: `curl B · ∇s = 0` on the regular region. -/
public theorem current_everywhere (h : IsNestedEquilibrium U Γ B p s)
    (hb : AnalyticOnNhd ℝ B U) (hf : AnalyticFlow (Y B) U φ)
    (hn : ∃ x ∈ U, ¬ OnClosedLine U B x) :
    ∀ x ∈ U \ Γ, inner ℝ (curl B x) (gradient s x) = 0 := by
  intro x hx
  by_contra hg
  have ho := (smooth_G h).continuousOn.isOpen_inter_preimage (Analytic.isOpen_regular h)
    (isOpen_ne_fun (continuous_id (X := ℝ)) (continuous_const (y := 0)))
  obtain ⟨y, hy, hi⟩ := exists_injective h hb hf hn ho (fun _ hz => hz.1.1) ⟨x, hx, hg⟩
  exact hy.2 (current_on_injective h hf hy.1 hi)

end QS.OpenLine
