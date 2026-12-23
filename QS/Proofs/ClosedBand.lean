module

public import QS.Proofs.ClosedLeaf
import QS.Proofs.NestedRegion
import QS.Proofs.ResonantAzimuthal
import QS.Proofs.ResonantBandFlow
import QS.Proofs.RegularAngularAction
import Mathlib.Analysis.Analytic.Uniqueness

/-! # The case of constant strength along the lines (step C1.5)

Let the field be quasisymmetric on the surfaces of an open interval. Either
`Y(F) ≠ 0` somewhere on every surface of a smaller interval, or `Y(F) = 0`
on the whole band. In the second case the strength still varies on the
surfaces of some interval (the lemma on constant strength), so the
direction of symmetry on these surfaces is that of the field. Then the
field lines over this interval are circles about a common line and the
field is invariant under the rotations about it, by the theorem on
resonant bands. The identity `DB · R = e × B` is analytic and continues to
the solid.
-/

namespace QS.Analytic

open Set Filter Topology JointBoozer OpenLine
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {D I : Set ℝ}

/-- The part of the regular region over an open set of labels is open. -/
public theorem band_open (h : IsNestedEquilibrium U Γ B p s) (ho : IsOpen I) :
    IsOpen {x | x ∈ U \ Γ ∧ s x ∈ I} :=
  h.label.smooth.continuousOn.isOpen_inter_preimage (Analytic.isOpen_regular h) ho

/-- Two analytic functions on the solid that agree on the flux surfaces of
a nonempty open interval agree on the solid. -/
public theorem analytic_band {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E3 → E} (h : IsNestedEquilibrium U Γ B p s)
    (hi : IsBandInterval (s '' (U \ Γ)) I)
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (he : ∀ t ∈ I, EqOn f g (leaf (U \ Γ) s t)) : EqOn f g U := by
  obtain ⟨t,ht⟩ := hi.2.2.2
  obtain ⟨x,hx,rfl⟩ := hi.1 ht
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg (connected_solid h.solid).2 hx.1
  filter_upwards [(band_open h hi.2.1).mem_nhds (x := x) ⟨hx,ht⟩] with y hy
  exact he _ hy.2 ⟨hy.1,rfl⟩

private theorem slope_interval (h : IsNestedEquilibrium U Γ B p s)
    (hd : IsBandInterval (s '' (U \ Γ)) D) (v : ℝ × ℝ)
    (he : ∃ t ∈ D, ∃ x ∈ leaf (U \ Γ) s t, slope B s v x ≠ 0) :
    ∃ I, IsBandInterval (s '' (U \ Γ)) I ∧ I ⊆ D ∧
      ∀ t ∈ I, ∃ x ∈ leaf (U \ Γ) s t, slope B s v x ≠ 0 := by
  let W := {x | x ∈ U \ Γ ∧ slope B s v x ≠ 0}
  have hw : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hc := (contDiffAt_slope (n := 1)
      ((h.equilibrium.field_smooth.contDiffAt (h.equilibrium.isOpen.mem_nhds hx.1.1)).of_le
        (by simp)) ((h.label.smooth.contDiffAt ((Analytic.isOpen_regular h).mem_nhds hx.1)).of_le (by simp))
      (h.nonzero x hx.1.1) v).continuousAt
    exact inter_mem ((Analytic.isOpen_regular h).mem_nhds hx.1) (hc.eventually_ne hx.2)
  obtain ⟨t,ht,x,hx,hv⟩ := he
  have hn := (hd.2.1.inter (Analytic.open_image (Analytic.frameHyp h) hw (fun _ hz => hz.1))).mem_nhds
    (x := t) ⟨ht,x,⟨hx.1,hv⟩,hx.2⟩
  obtain ⟨a,b,ht',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  have sub := hs.trans inter_subset_left
  refine ⟨Ioo a b, ⟨sub.trans hd.1,isOpen_Ioo,ordConnected_Ioo,⟨t,ht'⟩⟩,sub,fun u hu => ?_⟩
  obtain ⟨z,hz,hzu⟩ := (hs hu).2
  exact ⟨z,⟨hz.1,hzu⟩,hz.2⟩

private theorem leaf_band {t : ℝ} (ht : t ∈ I) :
    leaf {x | x ∈ U \ Γ ∧ s x ∈ I} s t = leaf (U \ Γ) s t := by
  ext x
  exact ⟨fun hx => ⟨hx.1.1,hx.2⟩, fun hx => ⟨⟨hx.1,hx.2.symm ▸ ht⟩,hx.2⟩⟩

private theorem regular_band (h : IsNestedEquilibrium U Γ B p s)
    (hi : IsBandInterval (s '' (U \ Γ)) I)
    (hq : ∀ t ∈ I, IsQuasisymmetricOn (leaf (U \ Γ) s t) B s) :
    IsRegularBand {x | x ∈ U \ Γ ∧ s x ∈ I} B p s I := by
  have ho := band_open h hi.2.1
  have sub : {x | x ∈ U \ Γ ∧ s x ∈ I} ⊆ U \ Γ := fun _ hz => hz.1
  have sub' := sub.trans sdiff_subset
  refine ⟨⟨ho,h.equilibrium.field_smooth.mono sub', h.equilibrium.pressure_smooth.mono sub',
    fun _ hx => h.nonzero _ (sub' hx), fun _ hx => h.equilibrium.solenoidal _ (sub' hx),
    fun _ hx => h.equilibrium.balance _ (sub' hx)⟩,ho,hi.2.1,hi.2.2.1,hi.2.2.2,?_,
    h.label.smooth.mono sub,fun _ hx => h.label.regular _ hx.1, fun _ hx => h.label.tangent _ hx.1,
    fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · ext t
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz.2
    · intro ht
      obtain ⟨z,hz,rfl⟩ := hi.1 ht
      exact ⟨z,⟨hz,ht⟩,rfl⟩
  · rw [leaf_band ht]
    exact h.label.compact _ (hi.1 ht)
  · rw [leaf_band ht]
    exact h.label.connected _ (hi.1 ht)
  · rw [leaf_band ht]
    obtain ⟨X,_,_,_,hX,-⟩ := hq t ht
    exact pressure_const_of_joint h hX

private theorem angular_leaves (h : IsNestedEquilibrium U Γ B p s) (ha : AnalyticOnNhd ℝ B U)
    (hq : ∀ t ∈ I, IsQuasisymmetricOn (leaf (U \ Γ) s t) B s)
    (hv : ∀ t ∈ I, ∃ x ∈ leaf (U \ Γ) s t, slope B s (0,1) x ≠ 0) :
    HasAngularLeaves {x | x ∈ U \ Γ ∧ s x ∈ I} B s I := by
  intro t ht
  rw [leaf_band ht]
  obtain ⟨X,M,N,b,hX,hcop,-,hper,hb⟩ := hq t ht
  refine ⟨X,M,N,b,hX,hcop,hper,?_,hb⟩
  by_contra! hc
  obtain ⟨x,hx,hne⟩ := hv _ ht
  apply hne
  apply leaf_zero (frameHyp h) hX (f := F B)
    (fun z hz => (F_analytic ha z hz.1.1).differentiableAt) _ 0 1 x hx
  rw [← hX.range_eq]
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  rw [F,F,hb,hb,hc _ ((M : ℝ) * v.1 - (N : ℝ) * v.2)]

/-- The slope is linear in the Boozer values of the frame direction. -/
public theorem slope_linear (B : E3 → E3) (s : E3 → ℝ) (x : E3) (b c : ℝ) :
    slope B s (b,c) x = b * slope B s (1,0) x + c * slope B s (0,1) x := by
  simp [slope, frameField, smul_eq_mul]
  ring

private theorem resonant (h : IsNestedEquilibrium U Γ B p s) (ha : AnalyticOnNhd ℝ B U)
    (hi : IsBandInterval (s '' (U \ Γ)) I)
    (hq : ∀ t ∈ I, IsQuasisymmetricOn (leaf (U \ Γ) s t) B s)
    (hv : ∀ t ∈ I, ∃ x ∈ leaf (U \ Γ) s t, slope B s (0,1) x ≠ 0)
    (hz : ∀ t ∈ I, ∀ x ∈ leaf (U \ Γ) s t, slope B s (1,0) x = 0) :
    IsAxisymmetric U B := by
  let V := {x | x ∈ U \ Γ ∧ s x ∈ I}
  have hr := regular_band h hi hq
  have hl := angular_leaves h ha hq hv
  obtain ⟨Φ,K,Ψ,A,a,hk,-⟩ := RegularAngularAction.proof V B p s I hr hl
  have he (t) (ht : t ∈ I) : a t = 0 := by
    obtain ⟨x,hx,hn⟩ := hv t ht
    have hxv : x ∈ V := ⟨hx.1,hx.2.symm ▸ ht⟩
    have heq : frameField B s (A t) (a t) x = K x := by
      have hd := hk.decomposition x hxv
      rw [hx.2] at hd
      rw [frameField, ← hd, strengthSq, inv_smul_smul₀ (show ‖B x‖ ^ 2 ≠ 0 from (F_pos (h.nonzero _ hx.1.1)).ne')]
    have hs : slope B s (A t,a t) x = 0 := by
      change fderiv ℝ (strengthSq B) x (frameField B s (A t) (a t) x) = 0
      rw [heq, hk.strength_deriv _ hxv]
    rw [slope_linear, hz t ht x hx, mul_zero, zero_add] at hs
    exact (mul_eq_zero.mp hs).resolve_right hn
  obtain ⟨o,e,_,hne,-,hm,-⟩ := ResonantAzimuthal.proof V B p s I hr hl Φ K Ψ A a hk I
    ⟨Subset.rfl,hi.2⟩ he
  refine ⟨o,e,hne,analytic_band h hi (f := fun x => fderiv ℝ B x (rotationField o e x))
    (g := fun x => cross e (B x)) ?_ ?_ ?_⟩
  · intro x hx
    have han : ContDiffAt ℝ ω (rotationField o e) x :=
      contDiffAt_cross contDiffAt_const (contDiffAt_id.sub contDiffAt_const)
    exact ((ha x hx).fderiv.contDiffAt.clm_apply han).analyticAt
  · intro x hx
    exact (contDiffAt_cross contDiffAt_const (ha x hx).contDiffAt).analyticAt
  · have hK : EqOn K (rotationField o e) V :=
      fun x hx => hm _ hx.2 (show x ∈ leaf V s (s x) from ⟨hx,rfl⟩)
    intro t ht x hx
    have hxv : x ∈ V := ⟨hx.1,hx.2.symm ▸ ht⟩
    have hc := hk.commute _ hxv
    change fderiv ℝ B x (K x) - fderiv ℝ K x (B x) = 0 at hc
    rw [hK hxv, (hK.eventuallyEq_of_mem (hr.label.isOpen.mem_nhds hxv)).fderiv_eq,
      (ResonantBand.hasFDerivAt_rotationField _ _ _).fderiv, ResonantBand.crossCLM_apply] at hc
    exact sub_eq_zero.mp hc

/-- Step C1.5. Either the field is axisymmetric, or `Y(F) ≠ 0` somewhere on
every surface of some smaller open interval. -/
public theorem varying_band (h : IsNestedEquilibrium U Γ B p s) (ha : AnalyticOnNhd ℝ B U)
    (hd : IsBandInterval (s '' (U \ Γ)) D)
    (hq : ∀ t ∈ D, IsQuasisymmetricOn (leaf (U \ Γ) s t) B s) :
    IsAxisymmetric U B ∨ ∃ I, IsBandInterval (s '' (U \ Γ)) I ∧ I ⊆ D ∧
      ∀ t ∈ I, ∃ x ∈ leaf (U \ Γ) s t, slope B s (1,0) x ≠ 0 := by
  by_cases hv : ∃ t ∈ D, ∃ x ∈ leaf (U \ Γ) s t, slope B s (1,0) x ≠ 0
  · exact Or.inr (slope_interval h hd _ hv)
  push Not at hv
  left
  have hj (t) (ht : t ∈ D) : ∃ X, IsJointChart (leaf (U \ Γ) s t) B s X := by
    obtain ⟨X,_,_,_,hX,-⟩ := hq t ht
    exact ⟨X,hX⟩
  obtain ⟨t,ht,hn⟩ := exists_varying_strength h ha hd.2.1 hd.2.2.2 hd.1 hj
  obtain ⟨X,hX⟩ := hj _ ht
  have he : ∃ x ∈ leaf (U \ Γ) s t, slope B s (0,1) x ≠ 0 := by
    by_contra! hz
    have hc := leaf_const (frameHyp h) hX (f := F B)
      (fun z hy => (F_analytic ha z hy.1.1).differentiableAt) (fun z hy b c => by
        change slope B s (b,c) z = 0
        rw [slope_linear, hv _ ht z hy, hz z hy, mul_zero, mul_zero, add_zero])
    apply hn
    intro x hx y hy
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hc _ hx _ hy)
  obtain ⟨I,hi,sub,hv'⟩ := slope_interval h hd _ ⟨t,ht,he⟩
  exact resonant h ha hi (fun u hu => hq _ (sub hu)) hv' (fun u hu => hv _ (sub hu))

end QS.Analytic
