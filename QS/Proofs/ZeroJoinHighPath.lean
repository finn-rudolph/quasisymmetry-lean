module

public import QS.Proofs.ZeroJoinHighJoin
public import QS.Defs.MagneticTime
import QS.Proofs.NonzeroJoinLines
import Mathlib.Tactic.LinearCombination
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Module

/-! A magnetic trajectory between two rotation orbits, with a nonzero
travel time even when the two orbits coincide. Adapted from
NonzeroJoinLines, choosing a lift of the endpoint off the orbit line. -/

@[expose] public section

namespace QS.Meridian.High

variable {A₀ : ℝ}

open Set Filter Topology NonzeroJoin
noncomputable section

theorem reparam_ne {V : Set E3} {B : E3 → E3} {G : E3 → ℝ} {c : ℝ → E3}
    (hcV : ∀ τ, c τ ∈ V) (hc : ∀ τ, HasDerivAt c ((G (c τ))⁻¹ • B (c τ)) τ)
    (hGc : Continuous fun τ => G (c τ)) (hGpos : ∀ τ, 0 < G (c τ)) {C : ℝ}
    (hC : ∀ τ, G (c τ) ≤ C) (τ₁ : ℝ) (ht : τ₁ ≠ 0) :
    ∃ (γ : ℝ → E3) (σ₁ : ℝ), σ₁ ≠ 0 ∧ IsMagneticTrajectory V B univ γ ∧ γ 0 = c 0 ∧ γ σ₁ = c τ₁ := by
  set g : ℝ → ℝ := fun τ => (G (c τ))⁻¹ with hg
  have hgc : Continuous g := hGc.inv₀ fun τ => (hGpos τ).ne'
  set σ : ℝ → ℝ := fun τ => ∫ r in (0 : ℝ)..τ, g r with hσ
  have hσd : ∀ τ, HasDerivAt σ (g τ) τ := fun τ =>
    (hgc.integral_hasStrictDerivAt 0 τ).hasDerivAt
  have hσc : Continuous σ := continuous_iff_continuousAt.mpr fun τ => (hσd τ).continuousAt
  have hCpos : 0 < C := lt_of_lt_of_le (hGpos 0) (hC 0)
  have hglow : ∀ τ, C⁻¹ ≤ g τ := fun τ => inv_anti₀ (hGpos τ) (hC τ)
  have hmono : StrictMono σ := strictMono_of_deriv_pos fun τ => by
    rw [(hσd τ).deriv]; exact inv_pos.mpr (hGpos τ)
  have hσ0 : σ 0 = 0 := by simp [hσ]
  have hmono2 : Monotone fun τ => σ τ - τ * C⁻¹ := by
    have hd : ∀ τ, HasDerivAt (fun τ => σ τ - τ * C⁻¹) (g τ - 1 * C⁻¹) τ := fun τ =>
      (hσd τ).sub ((hasDerivAt_id τ).mul_const C⁻¹)
    apply monotone_of_deriv_nonneg (fun τ => (hd τ).differentiableAt)
    intro τ
    rw [(hd τ).deriv]
    linarith [hglow τ]
  have htop : Tendsto σ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_mul_const (inv_pos.mpr hCpos))
    filter_upwards [eventually_ge_atTop 0] with τ hτ
    have := hmono2 hτ
    simp only [hσ0, zero_mul, sub_zero] at this
    simp only [id]
    linarith
  have hbot : Tendsto σ atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ (tendsto_id.atBot_mul_const (inv_pos.mpr hCpos))
    filter_upwards [eventually_le_atBot 0] with τ hτ
    have := hmono2 hτ
    simp only [hσ0, zero_mul, sub_zero] at this
    simp only [id]
    linarith
  have hsurj : Function.Surjective σ := hσc.surjective htop hbot
  set Θ := StrictMono.orderIsoOfSurjective σ hmono hsurj
  have hΘ : ∀ τ, Θ τ = σ τ := fun τ => rfl
  set θ : ℝ → ℝ := ⇑Θ.symm with hθ
  have hθc : Continuous θ := Θ.symm.continuous
  have hσθ : ∀ y, σ (θ y) = y := fun y => by rw [← hΘ]; exact Θ.apply_symm_apply y
  have hθσ : ∀ τ, θ (σ τ) = τ := fun τ => by rw [← hΘ]; exact Θ.symm_apply_apply τ
  have hθd : ∀ y, HasDerivAt θ (G (c (θ y))) y := by
    intro y
    have := HasDerivAt.of_local_left_inverse hθc.continuousAt (hσd (θ y))
      (inv_ne_zero (hGpos (θ y)).ne') (Eventually.of_forall hσθ)
    simpa [hg] using this
  refine ⟨fun y => c (θ y), σ τ₁, fun he => ht (hmono.injective (he.trans hσ0.symm)), ?_, by have h0 := hθσ 0; rw [hσ0] at h0; simp only [h0], by simp only [hθσ]⟩
  have hγd : ∀ y, HasDerivAt (fun y => c (θ y)) (B (c (θ y))) y := by
    intro y
    have := (hc (θ y)).scomp y (hθd y)
    rwa [smul_smul, mul_inv_cancel₀ (hGpos (θ y)).ne', one_smul] at this
  exact
    { isOpen := isOpen_univ
      interval := ordConnected_univ
      nonempty := univ_nonempty
      interior := fun y _ => hcV (θ y)
      velocity := fun y _ => (hγd y).hasDerivWithinAt }

/-- The return path from one translating joint chart of the leaf. -/
theorem lines_return_of_orbit {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (act : IsRegularAngularAction V B s I Φ K Ψ A a) {t : ℝ} (ht : t ∈ I) (ha : a t ≠ 0)
    {X : ℝ × ℝ → E3} {M N : ℤ} {ε : ℝ} (hX : IsJointChart (leaf V s t) B s X)
    (horb : HasAngularOrbit Φ K X M N ε)
    {y z : E3} (hy : y ∈ leaf V s t) (hz : z ∈ leaf V s t) :
    ∃ (γ : ℝ → E3) (τ₁ w : ℝ), τ₁ ≠ 0 ∧ IsMagneticTrajectory (leaf V s t) B univ γ ∧
      γ 0 = y ∧ γ τ₁ = Φ w z := by
  set k : ℝ × ℝ := ε • ((N : ℝ), (M : ℝ)) with hk
  have hK : ∀ u, K (X u) = fderiv ℝ X u k := fun u => (horb u).1
  have hΦ : ∀ u, ∀ v : ℝ, Φ v (X u) = X (u + v • k) := fun u => (horb u).2
  obtain ⟨β, hβ⟩ := chart_field_direction band hX
  have hdet := chart_independent band act ha hX hβ hK
  have hrange : Set.range X = leaf V s t := hX.range_eq
  obtain ⟨uy, rfl⟩ : y ∈ Set.range X := hrange ▸ hy
  obtain ⟨u, hu⟩ : z ∈ Set.range X := hrange ▸ hz
  obtain ⟨uz, rfl, htime⟩ : ∃ v, X v = z ∧ (v - uy).1*k.2 - k.1*(v - uy).2 ≠ 0 := by
    by_cases h : (u - uy).1*k.2 - k.1*(u - uy).2 = 0
    · simp only [Prod.fst_sub,Prod.snd_sub] at h
      by_cases h2 : k.2 = 0
      · have h1 : k.1 ≠ 0 := fun he => hdet (by simp [he,h2])
        refine ⟨(u.1,u.2+2*Real.pi), ((hX.fibers _ _).2
          ⟨⟨0,by simp⟩,⟨1,by simp⟩⟩).trans hu, ?_⟩
        simp only [Prod.fst_sub,Prod.snd_sub]
        rw [show (u.1 - uy.1) * k.2 - k.1 * (u.2+2*Real.pi - uy.2) = -(k.1 * (2*Real.pi)) by
          linear_combination h]
        exact neg_ne_zero.mpr (mul_ne_zero h1 (by positivity))
      · refine ⟨(u.1+2*Real.pi,u.2), ((hX.fibers _ _).2
          ⟨⟨1,by simp⟩,⟨0,by simp⟩⟩).trans hu, ?_⟩
        simp only [Prod.fst_sub,Prod.snd_sub]
        rw [show (u.1+2*Real.pi - uy.1)*k.2 - k.1*(u.2 - uy.2) = 2*Real.pi*k.2 by
          linear_combination h]
        exact mul_ne_zero (by positivity) h2
    · exact ⟨u,hu,h⟩
  -- the two straight lines meet
  set d := uz - uy
  set Dt := β.1 * k.2 - β.2 * k.1
  set τ₁ := (d.1 * k.2 - k.1 * d.2) / Dt
  set w := (β.2 * d.1 - β.1 * d.2) / Dt
  have hmeet : uy + τ₁ • β = uz + w • k := by
    have hd : uz = uy + d := by simp [d]
    rw [hd]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, τ₁, w]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, τ₁, w]
      field_simp
      ring
  -- the line of `B / F` through `y`
  have hXd : Differentiable ℝ X := hX.contDiff.differentiable (by simp)
  set c : ℝ → E3 := fun τ => X (uy + τ • β) with hc
  have hcS : ∀ τ, c τ ∈ leaf V s t := fun τ => hrange ▸ ⟨_, rfl⟩
  have hcd : ∀ τ, HasDerivAt c ((strengthSq B (c τ))⁻¹ • B (c τ)) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => uy + τ • β) β τ := by
      simpa using ((hasDerivAt_id τ).smul_const β).const_add uy
    have := (hXd (uy + τ • β)).hasFDerivAt.comp_hasDerivAt τ h1
    rw [hβ] at this
    exact this
  have hFcont : ContinuousOn (strengthSq B) V := by
    have := band.equilibrium.field_smooth.continuousOn
    exact (continuous_norm.comp_continuousOn this).pow 2
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun τ => (hcd τ).continuousAt
  have hGc : Continuous fun τ => strengthSq B (c τ) :=
    hFcont.comp_continuous hcc fun τ => (hcS τ).1
  have hGpos : ∀ τ, 0 < strengthSq B (c τ) := fun τ => by
    simp only [strengthSq]
    exact pow_pos (norm_pos_iff.mpr (band.equilibrium.nonzero _ (hcS τ).1)) 2
  obtain ⟨C, hC⟩ := (band.label.compact t ht).bddAbove_image
    (hFcont.mono fun x hx => hx.1)
  have hCb : ∀ τ, strengthSq B (c τ) ≤ C := fun τ => hC ⟨c τ, hcS τ, rfl⟩
  obtain ⟨γ, σ₁, hn, hγ, hγ0, hγ1⟩ :=
    reparam_ne hcS hcd hGc hGpos hCb τ₁ (div_ne_zero htime hdet)
  refine ⟨γ, σ₁, w, hn, hγ, ?_, ?_⟩
  · rw [hγ0]; simp [c]
  · rw [hγ1, hΦ]
    simp only [c, hmeet]

namespace Join

structure Path (b : Join A₀) where
  γ : ℝ → E3
  stays : ∀ t, γ t ∈ b.S
  velocity : ∀ t, HasDerivAt γ (b.B (γ t)) t

variable {b : Join A₀} {x y : E3}

theorem path (hx : x ∈ b.S) (hy : y ∈ b.S) :
    ∃ (p : b.Path) (t w : ℝ), t ≠ 0 ∧ p.γ 0 = x ∧ p.γ t = rotatePoint b.o b.e w y := by
  have h := b.setting
  obtain ⟨X,M,N,ε,hX,horb⟩ := b.orbit
  obtain ⟨γ,t,w,hn,hγ,h₀,h₁⟩ :=
    lines_return_of_orbit h.band h.action h.mem h.speed hX horb hx hy
  let p : b.Path := ⟨γ,fun t => hγ.interior (mem_univ t),
    fun t => (hγ.velocity t trivial).hasDerivAt univ_mem⟩
  exact ⟨p,t,w,hn,h₀,h₁.trans (flow_eq_rotatePoint_on_leaf h.action.action h.unit
    h.action.label_invariant (eqOn_of_matchesRotationToAllOrders h.flat) y hy w)⟩

end Join
end
end QS.Meridian.High
