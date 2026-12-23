module

public import QS.Proofs.ZeroJoinMeridianPitch
public import QS.Proofs.ZeroJoinMeridianForcing
public import QS.Proofs.ZeroJoinMeridianJets
public import QS.Proofs.ZeroJoinMeridianModes
import QS.Proofs.ZeroJoinCompare
import QS.Proofs.ZeroJoinFacts

/-! Common inputs to the mode estimates of `ZeroPairingJoin` and `FiniteOrderFrontier`.
Start with `JoinSetting.meridian_inputs`. The scalar equations are
`Regular.Ta`, `Tu`, `Xd`, `Xa`, `PH`, `Py`, `Pu`, `Xy`. Apply
`Controlled.directional` and `Controlled.jets` to the sources. -/

public section

namespace QS.Meridian

open Set
open scoped ContDiff

/-- Everything on one family of closed slabs, before taking any modes.
The constants may depend on the fixed collar radius and side. -/
structure Inputs (f : Meridian) (S C U : Set E3) (D : ℝ → Set E3)
    (v B : E3 → E3) (Ψ H : E3 → ℝ) : Prop where
  regular : f.Regular U
  slabs : Slabs S C U D
  smooth_v : ContDiffOn ℝ ∞ v U
  smooth_H : ContDiffOn ℝ ∞ H U
  estimates : Estimates f D (amplitude D v) v B Ψ H
  forcing : Forcing f U D (amplitude D v) v H
  unknowns : Variables f U D (amplitude D v) v H
  jets : ∀ x ∈ S, ∀ j : ℕ,
    iteratedFDeriv ℝ j Ψ x = iteratedFDeriv ℝ j f.ψ x ∧
    iteratedFDeriv ℝ j B x = iteratedFDeriv ℝ j f.star x ∧
    iteratedFDeriv ℝ j H x = 0

variable {f : Meridian} {S C U : Set E3} {D : ℝ → Set E3}
  {v B : E3 → E3} {Ψ H : E3 → ℝ}

/-- Transfer the three scalar bounds for a given frequency and point
to every Cartesian component. The same L works for any nonnegative weight,
including 1 and 1/n². -/
theorem Inputs.transfer (h : Inputs f S C U D v B Ψ H) :
    ∃ L > 0, ∀ ε M : ℝ, (∀ x ∈ D ε, ∀ i : Fin 3, |v x i| ≤ M) →
      ∀ x ∈ D ε, ∀ n : ℤ, ∀ w : ℝ, 0 ≤ w →
        ‖f.mode (f.y v) x n‖ ≤ w * amplitude D v ε →
        ‖f.mode (f.d v) x n‖ ≤ w * amplitude D v ε →
        ‖f.mode (f.u v) x n‖ ≤ w * amplitude D v ε →
        ∀ i : Fin 3, ‖azimuthalMode f.o f.e v x i n‖ ≤ L * w * M := by
  obtain ⟨K, hK, hk⟩ := h.regular.mode_bound h.slabs.compact h.slabs.inside
  refine ⟨K*3, by positivity, fun ε M hM x hx n w hw hy hd hu i => ?_⟩
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM x hx 0)
  have hF : amplitude D v ε ≤ 3*M :=
    amplitude_le (by positivity) fun z hz => norm_le_three_mul_of_abs_le (hM z hz)
  calc _ ≤ K * (w * amplitude D v ε) :=
          hk v h.smooth_v x (h.slabs.subset ε hx) i n _ hy hd hu
    _ ≤ K * (w * (3*M)) := by gcongr
    _ = _ := by ring

end QS.Meridian

namespace QS.JoinSetting

open Set Metric Meridian

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ c : ℝ}

/-- Shared reference and estimates in the setting and with the sign quantifiers
of both mode lemmas. The same profile works for every allowed radius. -/
theorem meridian_inputs (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
    (hc : ∀ x ∈ leaf V s t₀, Ψ x = c) :
    ∃ (α : ℝ → ℝ) (U : Set E3), α c = A t₀ ∧ (Meridian.reference o e Ψ α).Adapted U V Ψ s A ∧
      ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
        Inputs (Meridian.reference o e Ψ α) (leaf V s t₀) (cthickening r (leaf V s t₀)) U
          (joinSlab (leaf V s t₀) o e Ψ c r τ)
          (K - rotationField o e) B Ψ (currentDefect B Φ) := by
  obtain ⟨α, U, hα, ha, r₀, hr₀, hs⟩ := h.meridian_estimates hc
  refine ⟨α, U, hα, ha, r₀, hr₀, fun r hr τ hτ => ?_⟩
  obtain ⟨hD, he⟩ := hs r hr τ hτ
  have hv := h.contDiffOn_departure.mono ha.subset
  have hH := h.smooth_defect.mono ha.subset
  exact ⟨ha.regular, hD, hv, hH, he, he.forcing ha.regular hD hv hH,
    he.variables ha.regular hD hv hH, fun _ hx => h.meridian_jets hc ha hD hx⟩

end QS.JoinSetting
