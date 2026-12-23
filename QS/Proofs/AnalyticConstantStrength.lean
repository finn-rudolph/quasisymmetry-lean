module

public import QS.Defs.NestedEquilibrium
public import QS.Defs.RegularBand
public import Mathlib.Analysis.Analytic.Basic
import QS.Proofs.AnalyticRigidityReduction
import QS.Proofs.NonzeroJoinNormal
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Lib.SmoothFlowBasic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Not every surface of an interval has constant strength (step C1.5)

Let the flux surfaces with labels in a nonempty open set have Boozer
angles. Then the strength is not constant on at least one of them.

On a surface with Boozer angles the pressure is constant. If the strength
is constant on all these surfaces, then `B · ∇|B|² = 0` there, and on the
solid by analyticity. So `H = p + |B|²/2` is constant on field lines. It is
constant on one of the surfaces, `S`. If `H` has another value inside `S`,
an extremum of `H` over the inside is attained on a compact set of field
lines in the interior. If not, take a smaller flux surface as this set. On
the set the acceleration `(B · ∇)B = ∇H` vanishes. But a field line cannot
run straight inside a compact set: follow it for a short time from a point
where `x · B` is maximal.
-/

namespace QS.Analytic

open Set Filter Topology JointBoozer NonzeroJoin
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {t : ℝ}

/-- No nonempty compact level of a first integral consists entirely of
points of zero acceleration. -/
private theorem not_straight (h : IsNestedEquilibrium U Γ B p s)
    {V : Set E3} (ho : IsOpen V) (sub : V ⊆ U) {g : E3 → ℝ}
    (hd : ∀ x ∈ V, DifferentiableAt ℝ g x) (hi : ∀ x ∈ V, fderiv ℝ g x (B x) = 0)
    {a : ℝ} (hk : IsCompact (leaf V g a)) (hn : (leaf V g a).Nonempty)
    (hz : ∀ x ∈ leaf V g a, fderiv ℝ B x (B x) = 0) : False := by
  let f (x : E3) := inner ℝ x (B x)
  have hc : ContinuousOn f (leaf V g a) :=
    continuousOn_id.inner (h.equilibrium.field_smooth.continuousOn.mono (fun _ hx => sub hx.1))
  obtain ⟨x, hx, hm⟩ := hk.exists_isMaxOn hn hc
  have hb := h.equilibrium.field_smooth.contDiffAt (h.equilibrium.isOpen.mem_nhds (sub hx.1))
  obtain ⟨ε, hε, r, hr, ψ, flow, -⟩ :=
    SmoothFlow.exists_local_flow ho hx.1 (hb.of_le (by simp))
  let γ (t : ℝ) := ψ (t, x)
  obtain ⟨he, hγ⟩ := flow x (Metric.mem_ball_self hr)
  have he' : γ 0 = x := he
  have ht : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have dγ : HasDerivAt γ (B x) 0 := by
    simpa only [γ, he] using (hγ 0 ht).2
  have h0 (u) (hu : u ∈ Ioo (-ε) ε) : HasDerivAt (g ∘ γ) 0 u := by
    have d := (hd _ (hγ u hu).1).hasFDerivAt.comp_hasDerivAt u (hγ u hu).2
    rwa [hi _ (hγ u hu).1] at d
  have hmax : IsLocalMax (f ∘ γ) 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    have e := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz => (h0 z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (h0 z hz).deriv) hu ht
    simp only [Function.comp_apply, he'] at e ⊢
    exact hm ⟨(hγ u hu).1, e.trans hx.2⟩
  have dB : HasDerivAt (B ∘ γ) 0 0 := by
    have d := hb.differentiableAt (by simp)
    have d' : DifferentiableAt ℝ B (γ 0) := he'.symm ▸ d
    have H := d'.hasFDerivAt.comp_hasDerivAt 0 dγ
    rwa [he', hz x hx] at H
  have hzero := hmax.hasDerivAt_eq_zero (dγ.inner ℝ dB)
  simp [he', h.nonzero x (sub hx.1)] at hzero

private theorem eqn (h : IsNestedEquilibrium U Γ B p s) : IsEquilibrium U B p :=
  ⟨h.equilibrium.isOpen, h.equilibrium.field_smooth, h.equilibrium.pressure_smooth,
    h.nonzero, h.equilibrium.solenoidal, h.equilibrium.balance⟩

private theorem in_interior (h : IsNestedEquilibrium U Γ B p s) (ht : t ∈ s '' (U \ Γ))
    {x : E3} (hx : x ∈ inside U Γ s t) (hn : x ∉ leaf (U \ Γ) s t) :
    x ∈ interior (inside U Γ s t) := by
  rcases hx with hx | ⟨hy, hle⟩
  · exact (h.label.enclosed t ht).2 hx
  have hlt : s x < t := hle.lt_of_ne (fun he => hn ⟨hy, he⟩)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(frameHyp h).isOpen.mem_nhds hy,
    ((frameHyp h).contDiffAt_label hy).continuousAt.eventually (gt_mem_nhds hlt)] with y h1 h2
  exact Or.inr ⟨h1, le_of_lt h2⟩

private theorem total_diff (h : IsNestedEquilibrium U Γ B p s) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ (totalPressure B p) x := by
  have hm := h.equilibrium.isOpen.mem_nhds hx
  have hF : DifferentiableAt ℝ (strengthSq B) x :=
    ((h.equilibrium.field_smooth.contDiffAt hm).differentiableAt (by simp)).norm_sq ℝ
  unfold totalPressure
  simp only [div_eq_mul_inv]
  exact ((h.equilibrium.pressure_smooth.contDiffAt hm).differentiableAt (by simp)).add
    (hF.mul (differentiableAt_const _))

/-- A flux surface cannot have constant strength and constant pressure if
`B · ∇|B|² = 0` everywhere inside it. No analyticity is used. -/
public theorem no_constant_boundary (h : IsNestedEquilibrium U Γ B p s)
    (ht : t ∈ s '' (U \ Γ))
    (hf : ∀ x ∈ inside U Γ s t, fderiv ℝ (fun y => ‖B y‖ ^ 2) x (B x) = 0)
    (hconst : HasConstantStrength (leaf (U \ Γ) s t) B)
    (hp : ∀ x ∈ leaf (U \ Γ) s t, ∀ y ∈ leaf (U \ Γ) s t, p x = p y) : False := by
  let D := inside U Γ s t
  let H := totalPressure B p
  have hk : IsCompact D := (h.label.enclosed t ht).1
  have sub : D ⊆ U := by
    rintro x (hx | hx)
    · exact h.axis.1 hx
    · exact hx.1.1
  have hc : ContinuousOn H D := fun _ hx => (total_diff h (sub hx)).continuousAt.continuousWithinAt
  have hkill (x) (hx : x ∈ D) : fderiv ℝ H x (B x) = 0 := by
    have hm := h.equilibrium.isOpen.mem_nhds (sub hx)
    have hd := (h.equilibrium.field_smooth.contDiffAt hm).differentiableAt (by simp)
    have he : fderiv ℝ (strengthSq B) x (B x) = 0 := hf x hx
    rw [fderiv_strengthSq_apply' hd] at he
    rw [fderiv_totalPressure_apply hd
      ((h.equilibrium.pressure_smooth.contDiffAt hm).differentiableAt (by simp)),
      fderiv_eq_inner_gradient, ← h.equilibrium.balance x (sub hx), inner_cross_self_right]
    linarith
  obtain ⟨z, hz⟩ : (leaf (U \ Γ) s t).Nonempty := (h.label.connected t ht).1
  have zd : z ∈ D := Or.inr ⟨hz.1, hz.2.le⟩
  have boundary (x) (hx : x ∈ leaf (U \ Γ) s t) : H x = H z := by
    simp only [H, totalPressure, strengthSq, hp x hx z hz, hconst x hx z hz]
  have accel (x) (hx : x ∈ D) (he : IsLocalExtr H x) : fderiv ℝ B x (B x) = 0 := by
    rw [field_convective (eqn h) (sub hx), gradient, he.fderiv_eq_zero, map_zero]
  have extremal (x) (hx : x ∈ D) (hm : IsExtrOn H D x) : H x = H z := by
    by_contra hn
    have mem (y) (hy : y ∈ D) (he : H y = H x) : y ∈ interior D :=
      in_interior h ht hy (fun hw => hn (he.symm.trans (boundary y hw)))
    have eq : leaf (interior D) H (H x) = D ∩ H ⁻¹' {H x} := by
      ext y
      exact ⟨fun h => ⟨interior_subset h.1, h.2⟩, fun h => ⟨mem y h.1 h.2, h.2⟩⟩
    refine not_straight h isOpen_interior (interior_subset.trans sub)
      (fun _ hy => total_diff h (sub (interior_subset hy)))
      (fun _ hy => hkill _ (interior_subset hy)) (a := H x) ?_ ⟨x, mem x hx rfl, rfl⟩ ?_
    · rw [eq]
      exact hk.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hk.isClosed isClosed_singleton)
        inter_subset_left
    · rintro y ⟨hy, he⟩
      apply accel y (interior_subset hy)
      rcases hm with hm | hm
      · exact .inl (IsMinOn.isLocalMin (fun w hw => he.le.trans (hm hw))
          (mem_interior_iff_mem_nhds.mp hy))
      · exact .inr (IsMaxOn.isLocalMax (fun w hw => (hm hw).trans he.ge)
          (mem_interior_iff_mem_nhds.mp hy))
  obtain ⟨m, hm, hmin⟩ := hk.exists_isMinOn ⟨z, zd⟩ hc
  obtain ⟨M, hM, hmax⟩ := hk.exists_isMaxOn ⟨z, zd⟩ hc
  have e (x) (hx : x ∈ D) : H x = H z :=
    le_antisymm ((hmax hx).trans (extremal M hM (.inr hmax)).le)
      ((extremal m hm (.inl hmin)).ge.trans (hmin hx))
  -- If H is constant everywhere inside, use a smaller flux surface.
  obtain ⟨u, hu, hut⟩ := h.label.small t (hz.2 ▸ h.label.pos z hz.1)
  have hu' : s u ∈ s '' (U \ Γ) := ⟨u, hu, rfl⟩
  refine not_straight h (frameHyp h).isOpen sdiff_subset
    (fun _ hx => ((frameHyp h).contDiffAt_label hx).differentiableAt (by simp)) ?_
    (h.label.compact _ hu') (h.label.connected _ hu').1 ?_
  · intro x hx
    rw [fderiv_eq_inner_gradient, real_inner_comm, h.label.tangent x hx]
  · rintro x ⟨hx, he⟩
    have hlt := he.trans_lt hut
    have hxD : x ∈ D := Or.inr ⟨hx, hlt.le⟩
    have hi := in_interior h ht hxD (fun hw => hlt.ne hw.2)
    apply accel x hxD
    exact .inl (IsMinOn.isLocalMin (fun y hy => ((e x hxD).trans (e y hy).symm).le)
      (mem_interior_iff_mem_nhds.mp hi))

/-- The pressure is constant on a flux surface with Boozer angles. -/
public theorem pressure_const_of_joint (h : IsNestedEquilibrium U Γ B p s)
    {X : ℝ × ℝ → E3} (hX : IsJointChart (leaf (U \ Γ) s t) B s X) :
    ∀ x ∈ leaf (U \ Γ) s t, ∀ y ∈ leaf (U \ Γ) s t, p x = p y := by
  have hF := frameHyp h
  obtain ⟨A, hA⟩ := chart_basis hF hX
  have hd (u) := (h.equilibrium.pressure_smooth.contDiffAt
    (h.equilibrium.isOpen.mem_nhds (chart_mem hX u).1.1)).differentiableAt (by simp)
  have he (u) : fderiv ℝ (p ∘ X) u = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hu := chart_mem hX u
    rw [fderiv_comp u (hd u) (chart_differentiable hX u), ContinuousLinearMap.comp_apply,
      hA, fderiv_eq_inner_gradient, ← h.equilibrium.balance _ hu.1.1, inner_cross_eq,
      cross_frameField (hF.nonzero _ hu.1) (hF.tangent _ hu.1), real_inner_smul_right,
      current_tangent hF hX _ hu, mul_zero, zero_apply]
  rw [← hX.range_eq]
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact is_const_of_fderiv_eq_zero (fun w => (hd w).comp w (chart_differentiable hX w)) he u v

private theorem along_field_of_const (h : IsNestedEquilibrium U Γ B p s)
    {X : ℝ × ℝ → E3} (hX : IsJointChart (leaf (U \ Γ) s t) B s X)
    (hc : HasConstantStrength (leaf (U \ Γ) s t) B)
    {x : E3} (hx : x ∈ leaf (U \ Γ) s t) :
    fderiv ℝ (fun y => ‖B y‖ ^ 2) x (B x) = 0 := by
  rw [← hX.range_eq] at hx
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨A, hA⟩ := chart_basis (frameHyp h) hX
  have he : (fun z => ‖B (X z)‖ ^ 2) = fun _ => ‖B (X u)‖ ^ 2 :=
    funext fun z => congrArg (· ^ 2) (hc _ (chart_mem hX z) _ (chart_mem hX u))
  have hz := chart_slope (frameHyp h) hX hA u (A.symm (‖B (X u)‖ ^ 2, 0))
  rw [he, fderiv_fun_const, A.apply_symm_apply] at hz
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr (h.nonzero _ (chart_mem hX u).1.1))
  simpa [slope, frameField, ← mul_smul, hn] using hz.symm

/-- Step C1.5, the lemma on constant strength. If the surfaces with labels
in a nonempty open set have Boozer angles, the strength varies on one of
them. The label need only be smooth. -/
public theorem exists_varying_strength (h : IsNestedEquilibrium U Γ B p s)
    (ha : AnalyticOnNhd ℝ B U) {I : Set ℝ} (ho : IsOpen I) (hn : I.Nonempty)
    (sub : I ⊆ s '' (U \ Γ))
    (hj : ∀ t ∈ I, ∃ X, IsJointChart (leaf (U \ Γ) s t) B s X) :
    ∃ t ∈ I, ¬ HasConstantStrength (leaf (U \ Γ) s t) B := by
  by_contra! hc
  obtain ⟨t, ht⟩ := hn
  obtain ⟨x, hx, rfl⟩ := sub ht
  let d (z : E3) := fderiv ℝ (fun y => ‖B y‖ ^ 2) z (B z)
  have han : AnalyticOnNhd ℝ d U := by
    intro z hz
    have hb := (ha z hz).contDiffAt (n := ω)
    exact (((hb.norm_sq ℝ).fderiv_right (m := ω) le_top).clm_apply hb).analyticAt
  have he : d =ᶠ[𝓝 x] 0 := by
    filter_upwards [(frameHyp h).isOpen.mem_nhds hx,
      ((frameHyp h).contDiffAt_label hx).continuousAt.eventually (ho.eventually_mem ht)]
      with y hy hI
    obtain ⟨X, hX⟩ := hj _ hI
    exact along_field_of_const h hX (hc _ hI) ⟨hy, rfl⟩
  have hd := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (connected_solid h.solid).isPreconnected hx.1 he
  obtain ⟨X, hX⟩ := hj _ ht
  refine no_constant_boundary h (sub ht) ?_ (hc _ ht) (pressure_const_of_joint h hX)
  rintro z (hz | hz)
  · exact hd (h.axis.1 hz)
  · exact hd hz.1.1

end QS.Analytic
