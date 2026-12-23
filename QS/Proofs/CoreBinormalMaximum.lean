module

public import QS.Proofs.CoreBinormalTube
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Interpolation along B on compact sublevels. The only curves needed
are local, through points maximizing |f + δg|. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {U Γ S : Set E3} {s p Ψ f g : E3 → ℝ} {I : Set ℝ} {B X Y K : E3 → E3}
    {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ} {x : E3}
    {T : Tube U Γ s I X Y}

@[expose] def Tangent (S : Set E3) (B : E3 → E3) :=
  ∀ y ∈ S, ∃ α : ℝ → E3, α 0 = y ∧ HasDerivAt α (B y) 0 ∧ ∀ᶠ z in 𝓝 (0:ℝ), α z ∈ S

theorem tangent_levels (T : Tube U Γ s I X Y) (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hrank : ∀ x ∈ Γ, primitiveRank Ψ x = 1) :
    ∀ᶠ t in T.small, Tangent (inside U Γ s t) B := by
  obtain ⟨σ, -, -, hl⟩ := signed_inside hF hC hrank
  have hU := hF.equilibrium.isOpen
  filter_upwards [T.near hl] with t ht y hy
  have hyU : y ∈ U := hy.elim (fun h => hF.axis.1 h) fun h => h.1.1
  have hd : ContDiffAt ℝ 1 B y := (hF.equilibrium.field_smooth.contDiffAt
    (hU.mem_nhds hyU)).of_le (by simp)
  obtain ⟨α, h0, hd', hh⟩ := local_curve_level (b := signed Ψ Ψ₀ σ) hd (by
    filter_upwards [hU.mem_nhds hyU] with z hz
    have hp := differentiableAt_of_contDiffOn hU hC.extended.primitive.smooth hz
    refine ⟨differentiableAt_of_contDiffOn hU (signed_smooth hC.extended.primitive.smooth) hz, ?_⟩
    rw [signed_d hp, fderiv_eq_inner_gradient, hC.extended.primitive.gradient_eq z hz,
      inner_cross_self_left, mul_zero])
  have hc : Tendsto α (𝓝 0) (𝓝 y) := by rw [← h0]; exact hd'.continuousAt
  refine ⟨α, h0, hd', ?_⟩
  filter_upwards [hc.eventually (ht y hy).2, hh] with z hz he
  exact hz he.le t hy

theorem abs_max (hS : IsCompact S) (ht : Tangent S B)
    (hf : ∀ y ∈ S, DifferentiableAt ℝ f y) (hx : x ∈ S) :
    ∃ y ∈ S, dirB B f y = 0 ∧ |f x| ≤ |f y| := by
  obtain ⟨y, hy, hm⟩ := hS.exists_isMaxOn ⟨x, hx⟩
    (show ContinuousOn (fun y => |f y|) S from
      fun y hy => (hf y hy).continuousAt.abs.continuousWithinAt)
  refine ⟨y, hy, ?_, hm hx⟩
  obtain ⟨α, h0, hd, hc⟩ := ht y hy
  have hd' := (show DifferentiableAt ℝ f (α 0) by rw [h0]; exact hf y hy).hasFDerivAt.comp_hasDerivAt
    0 hd
  rw [h0, fderiv_eq_dirB] at hd'
  rw [← hd'.deriv]
  rcases le_total 0 (f y) with h | h
  · apply IsLocalMax.deriv_eq_zero
    filter_upwards [hc] with z hz
    change f (α z) ≤ f (α 0)
    rw [h0, ← abs_of_nonneg h]
    exact (le_abs_self _).trans (hm hz)
  · apply IsLocalMin.deriv_eq_zero
    filter_upwards [hc] with z hz
    change f (α 0) ≤ f (α z)
    have hh : |f (α z)| ≤ |f y| := hm hz
    rw [abs_of_nonpos h] at hh
    rw [h0]
    linarith [neg_le_abs (f (α z))]

theorem abs_drift (hS : IsCompact S) (ht : Tangent S B)
    (hf : ∀ y ∈ S, DifferentiableAt ℝ f y) (hg : ∀ y ∈ S, DifferentiableAt ℝ g y)
    {δ m b c d : ℝ} (hδ : 0 < δ)
    (hb : ∀ y ∈ S, |m * (dirB B f y - g y)| ≤ b)
    (hc : ∀ y ∈ S, |m * dirB B g y| ≤ c)
    (hd : ∀ y ∈ S, |m * f y| ≤ d) (hx : x ∈ S) :
    δ * |m * g x| ≤ δ * (b + δ * c) + 2 * d := by
  obtain ⟨y, hy, h0, hm⟩ := abs_max (f := fun y => f y + δ * g y) hS ht
    (fun z hz => (hf z hz).add ((hg z hz).const_mul δ)) hx
  rw [← fderiv_eq_dirB, fderiv_fun_add (hf y hy) ((hg y hy).const_mul δ),
    fderiv_const_mul (hg y hy), add_apply, smul_apply, smul_eq_mul,
    fderiv_eq_dirB, fderiv_eq_dirB] at h0
  have h1 := abs_le.mp (hb _ hy)
  have h2 := mul_le_mul_of_nonneg_left (hc _ hy) hδ.le
  have h3 : |m * g y| ≤ b + δ * c := by
    rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ] at h2
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [congrArg (m * ·) h0]
  have h4 := mul_le_mul_of_nonneg_left hm (abs_nonneg m)
  rw [← abs_mul, ← abs_mul, mul_add, mul_left_comm m δ, mul_add, mul_left_comm m δ] at h4
  have h5 := h4.trans (abs_add_le _ _)
  have h6 := abs_sub (m * f x + δ * (m * g x)) (m * f x)
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ] at h6
  rw [abs_mul δ, abs_of_pos hδ] at h5
  linarith [hd _ hx, hd _ hy, mul_le_mul_of_nonneg_left h3 hδ.le]

theorem tiny_drift (ht : ∀ᶠ t in T.small, Tangent (inside U Γ s t) B)
    (hs : ∀ᶠ y in 𝓝ˢ Γ, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y)
    (hr : T.Tiny (fun y => dirB B f y - g y))
    (h : (T.Tiny f ∧ T.Controlled (dirB B g)) ∨ (T.Controlled f ∧ T.Tiny (dirB B g))) :
    T.Tiny g := by
  apply Tube.tiny_of_uniform
  intro ε hε
  have key : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in T.small, ∀ m, Tube.scale X Y (inside U Γ s t) m →
      ∀ y ∈ inside U Γ s t, |m * f y| ≤ δ * ε / 8 ∧ |m * dirB B g y| ≤ ε / (4 * δ) := by
    rcases h with ⟨hf, hg⟩ | ⟨hf, hg⟩
    · obtain ⟨C, hc, hb⟩ := hg.uniform
      let δ := ε / (4 * C)
      have hd : 0 < δ := by unfold δ; positivity
      refine ⟨δ, hd, ?_⟩
      filter_upwards [hb, hf.uniform (ε := δ * ε / 8) (by positivity)] with t h1 h2 m hm y hy
      exact ⟨h2 m hm y hy, (h1 m hm y hy).trans (by unfold δ; field_simp; exact le_rfl)⟩
    · obtain ⟨C, hc, hb⟩ := hf.uniform
      let δ := 8 * C / ε
      have hd : 0 < δ := by unfold δ; positivity
      refine ⟨δ, hd, ?_⟩
      filter_upwards [hb, hg.uniform (ε := ε / (4 * δ)) (by positivity)] with t h1 h2 m hm y hy
      exact ⟨(h1 m hm y hy).trans (by unfold δ; field_simp; exact le_rfl), h2 m hm y hy⟩
  obtain ⟨δ, hd, hb⟩ := key
  filter_upwards [T.levels, T.near hs, ht, hb, hr.uniform (ε := ε / 2) (by positivity)]
    with t ht hs ht' hb hr m hm y hy
  have hh := abs_drift (T.compact _ ht) ht' (fun z hz => (hs z hz).1)
    (fun z hz => (hs z hz).2) hd (hr m hm)
    (fun z hz => (hb m hm z hz).2) (fun z hz => (hb m hm z hz).1) hy
  apply le_of_mul_le_mul_left _ hd
  refine hh.trans (le_of_eq ?_)
  field_simp
  ring

end QS.CoreBinormal
