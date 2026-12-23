module

public import QS.Statements.FiniteOrderFrontier_of
import QS.Proofs.FiniteOrderCommonLine
import QS.Proofs.TranslationAction
import QS.Proofs.FrontierBand
import QS.Proofs.JointBoozerChange

/-! Continuation across a finite-order frontier by a split on the pairing.

* Use `FiniteOrderCommonLine` for the known side below `t₀` and its mirror `CommonLine.above`
  for the known side above. It gives a collar `E = (t₀ - δ, t₀ + δ)` in which every other leaf
  varies, the strength is invariant under the translation, and `Z` matches the rotation to all
  orders on `S_{t₀}`.
* `TranslationAction.regularAngularAction` restricts the translation to a regular
  angular action on `{x ∈ V | s x ∈ E}`.
* The `IsoJoin` on that collar is `Valid`: the varying leaves get a primitive representation
  from `CommonLine.leaf_phase`, the joining leaf keeps its chart, and its strength is constant
  by the order-zero jet.
* Use `IsodynamicZeroPairingJoin` if `A t₀ = 0` and `IsodynamicNonzeroPairingJoin` otherwise,
  both with `D = E`. -/

namespace QS

open Set FrontierBand CommonLine JointBoozer

private theorem norm_eq_of_strengthSq {B : E3 → E3} {x y : E3}
    (h : strengthSq B x = strengthSq B y) : ‖B x‖ = ‖B y‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

public theorem FiniteOrderFrontier_of.proof : FiniteOrderFrontier_of := by
  rintro ⟨ha, hb, hc⟩ V B p s I X M N Φ Z o e t₀ h hjet
  -- The common line on the known side, below by the hypothesis, above by its mirror
  have hA : ∃ δ : ℝ, 0 < δ ∧ Ioo (t₀ - δ) (t₀ + δ) ⊆ I ∧
      (∀ t : ℝ, 0 < |t - t₀| → |t - t₀| < δ → ¬ HasConstantStrength (leaf V s t) B) ∧
      (∀ x ∈ V, |s x - t₀| < δ → ∀ v : ℝ, strengthSq B (Φ v x) = strengthSq B x) ∧
      MatchesRotationToAllOrders (leaf V s t₀) Z o e := by
    rcases h.known with hk | hk
    · exact ha V B p s I X M N Φ Z o e t₀ h hk hjet
    · exact above h hk hjet
  obtain ⟨δ, hδ, hsub, hvary, hinv, hflat⟩ := hA
  have hE : IsBandInterval I (Ioo (t₀ - δ) (t₀ + δ)) :=
    ⟨hsub, isOpen_Ioo, ordConnected_Ioo, ⟨t₀, by constructor <;> linarith⟩⟩
  have ht₀ : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have habs : ∀ {t : ℝ}, t ∈ Ioo (t₀ - δ) (t₀ + δ) → |t - t₀| < δ := fun ht =>
    abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hinvE : ∀ x ∈ V, s x ∈ Ioo (t₀ - δ) (t₀ + δ) → ∀ v : ℝ,
      strengthSq B (Φ v x) = strengthSq B x := fun x hx hxE v => hinv x hx (habs hxE) v
  -- The regular angular action on the collar
  obtain ⟨Ψ, A, w, act⟩ := TranslationAction.regularAngularAction h.band h.translation hE hinvE
  let d : IsoJoin := ⟨{x ∈ V | s x ∈ Ioo (t₀ - δ) (t₀ + δ)}, B, p, s, Ioo (t₀ - δ) (t₀ + δ),
    Φ, Z, Ψ, A, w, o, e, t₀⟩
  have hS : d.S = leaf V s t₀ := leaf_sep ht₀
  have core : d.Core := ⟨regularBand_sep h.band hE, act, h.unit, ht₀, hS ▸ hflat⟩
  have hfam := h.translation.family
  have hF := frameHyp_of_band h.band
  have leaves : HasIsodynamicJoin d.V d.B d.s d.I d.t₀ := by
    refine ⟨fun t ht hne => ?_, ⟨X t₀, ?_⟩, ?_⟩
    · have htI := hsub ht
      have hY := hfam.chart t htI
      have hnc := hvary t (abs_pos.2 (sub_ne_zero.2 hne)) (habs ht)
      unfold HasConstantStrength at hnc
      push Not at hnc
      obtain ⟨x, hx, y, hy, hxy⟩ := hnc
      rw [← hY.range_eq] at hx hy
      obtain ⟨u₁, rfl⟩ := hx
      obtain ⟨u₂, rfl⟩ := hy
      have hvar : strengthSq B (X t u₁) ≠ strengthSq B (X t u₂) := fun heq =>
        hxy (norm_eq_of_strengthSq heq)
      obtain ⟨M', N', b, hph⟩ :=
        leaf_phase hF (h.band.label.compact t htI) hY (h.quasisymmetric t htI) hvar
      refine ⟨X t, M', N', b, ?_, hph⟩
      change IsJointChart (leaf {x ∈ V | s x ∈ Ioo (t₀ - δ) (t₀ + δ)} s t) B s (X t)
      rw [leaf_sep ht]
      exact hY
    · change IsJointChart (leaf {x ∈ V | s x ∈ Ioo (t₀ - δ) (t₀ + δ)} s t₀) B s (X t₀)
      rw [leaf_sep ht₀]
      exact hfam.chart t₀ h.mem
    · change HasConstantStrength (leaf {x ∈ V | s x ∈ Ioo (t₀ - δ) (t₀ + δ)} s t₀) B
      rw [leaf_sep ht₀]
      have hY := hfam.chart t₀ h.mem
      intro x hx y hy
      rw [← hY.range_eq] at hx hy
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨u', rfl⟩ := hy
      have h0 := hjet.1 0 le_rfl u u'
      simp only [iteratedDeriv_zero] at h0
      exact norm_eq_of_strengthSq h0
  have valid : d.Valid := ⟨core, leaves⟩
  -- the pairing split, with the whole collar as D
  have hcol : d.Collar (Ioo (t₀ - δ) (t₀ + δ)) := by
    rcases eq_or_ne (d.A d.t₀) 0 with hz | hn
    · exact hb d valid hz _ (isBandInterval_self hE) ht₀
    · refine hc d valid hn X M N ?_ hjet.2 _ (isBandInterval_self hE) ht₀
      exact ⟨jointFamily_sep hfam hsub subset_rfl, h.translation.coprime, act.action,
        fun t ht => h.translation.orbit t (hsub ht)⟩
  obtain ⟨E', hE', ht', hm⟩ := hcol
  refine ⟨E', isBandInterval_trans hE hE', ht', fun t ht => ?_⟩
  have h1 := hm t ht
  change Set.EqOn Z (rotationField o e) (leaf {x ∈ V | s x ∈ Ioo (t₀ - δ) (t₀ + δ)} s t) at h1
  rwa [leaf_sep (hE'.1 ht)] at h1

end QS
