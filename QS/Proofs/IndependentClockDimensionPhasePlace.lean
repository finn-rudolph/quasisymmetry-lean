module

public import QS.Lib.IndependentClockDimensionBoundaryPlace
public import QS.Lib.IndependentClockDimensionLift
public import QS.Proofs.IndependentClockDimensionNormPole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The unit tilt ratio, inverse curvature zero and first-harmonic
zero can be imposed simultaneously on a refinement of the original
place. Only the phase at the boundary is prescribed. -/

@[expose] public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock ActiveClock.Polar IntermediateField LaurentSeries MomentField

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {o : ℂ⸨X⸩ → ℚ}

structure BoundaryPoint (d : PressureData) (s : ℝ) (o : ℂ⸨X⸩ → ℚ) (u : ℂ⸨X⸩)
    (V : ValuationSubring ℂ⸨X⸩) : Prop where
  const : ∀ c : ℂ, HahnSeries.C c ∈ V
  refine : ∀ z, Higher o z 0 → z ∈ V.nonunits
  ratio : u-1 ∈ V.nonunits
  inverse : (taylorAt d.k s)⁻¹ ∈ V.nonunits
  phase : signedClock d s ∈ V
  dual : (signedClock d s)⁻¹ ∈ V
  cosine : taylorAt (d.modes.a 1 1) s ∈ V.nonunits

theorem boundary_point (h : Chart d J s) (m : NormPole d s o)
    {u : ℂ⸨X⸩} (hu : ¬Slice.Over (reals (base d s)) o u) (hb : OrdGe o u 0) :
    ∃ V, BoundaryPoint d s o u V := by
  let ξ := signedClock d s
  let A := (⊥ : IntermediateField ℂ ℂ⸨X⸩)
  let T := d.pairClockField s
  have hr : Transcendental ℂ ξ := by
    have hh := pairClock_transcendental h.regular.transverse s
    unfold ξ signedClock
    split
    · exact fun ha => hh (IsAlgebraic.inv_iff.mp ha)
    exact hh
  have hz : Transcendental A ξ :=
    fun ha => hr (IsAlgebraic.tower_top ℂ ha)
  have hk : Transcendental T (taylorAt d.k s)⁻¹ :=
    fun ha => h.independent (IsAlgebraic.inv_iff.mp ha)
  obtain ⟨c,hc,hc'⟩ := signed_pair h.regular h.center (j := 1) (m := 1)
    (by decide) (by unfold TransportPairs.slot;decide)
  obtain ⟨t,ht,ht'⟩ := phase_zero c
  obtain ⟨V,hl,hx,hk',hu',hs⟩ := Refine.simultaneous
    (A := A.toSubfield.toSubring) (R := T.toSubfield.toSubring)
    (B := reals (base d s)) m.order m.unit (show A ≤ T from bot_le)
    (clock_le_base d s) hz (signed_mem d s) hk (inv_mem (k_mem_base d s)) (C_mem A t) hu hb
  have ha (r : ℂ) : (HahnSeries.C r : ℂ⸨X⸩) ∈ V := hl (C_mem A r)
  have hξ : ξ ∈ V := by
    have hh : ξ-HahnSeries.C t ∈ V := ValuationSubring.nonunits_le hx
    exact (sub_add_cancel ξ _ ▸ V.toSubring.add_mem hh (ha t))
  have hv : ξ⁻¹ ∈ V := by
    by_contra hv
    have h₁ : ξ ∈ V.nonunits := (V.mem_nonunits_iff_or).mpr (.inr hv)
    have h₂ := V.nonunits.sub_mem h₁ hx
    rw [sub_sub_cancel] at h₂
    apply ((V.mem_nonunits_iff_or.mp h₂).resolve_left (HahnSeries.C_ne_zero ht))
    simpa only [map_inv₀] using ha t⁻¹
  refine ⟨V,ha,hs,hu',hk',hξ,hv,?_⟩
  let z := taylorAt (d.modes.a 1 1) s
  have he : 2*z*ξ = HahnSeries.C c*(ξ+HahnSeries.C t)*(ξ-HahnSeries.C t) := by
    have hn : ξ ≠ 0 := signed_ne d s
    have h₁ : c*t^2+starRingEnd ℂ c = 0 := by
      rw [← mul_one (starRingEnd ℂ c),← inv_mul_cancel₀ ht,sq]
      linear_combination t*ht'
    have h₂ := congrArg (HahnSeries.C : ℂ →+* ℂ⸨X⸩) h₁
    rw [map_add,map_mul,map_pow,map_zero] at h₂
    rw [pow_one] at hc hc'
    change _ = HahnSeries.C c * ξ at hc
    change _ = HahnSeries.C _ * ξ⁻¹ at hc'
    unfold z
    linear_combination ξ*hc+ξ*hc'+HahnSeries.C (starRingEnd ℂ c)*(inv_mul_cancel₀ hn)+h₂
  have hh := Lift.mul_small (V.toSubring.mul_mem (ha c) (V.toSubring.add_mem hξ (ha t))) hx
  rw [← he] at hh
  have h₂ : (2:ℂ⸨X⸩)⁻¹ ∈ V := by simpa only [map_inv₀,map_ofNat] using ha ((2:ℂ)⁻¹)
  have h₃ := Lift.mul_small h₂ (Lift.mul_small hv hh)
  rw [mul_comm _ ξ,inv_mul_cancel_left₀ (signed_ne d s),inv_mul_cancel_left₀ two_ne] at h₃
  exact h₃

end QS.IndependentClock
