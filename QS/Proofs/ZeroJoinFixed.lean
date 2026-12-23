module

public import QS.Proofs.ZeroJoinEstimates
public import QS.Proofs.ZeroJoinFixedNormalize
public import QS.Proofs.ZeroJoinFixedVanishing
import QS.Proofs.ZeroJoinShrink
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.MetricSpace.Thickening

/-! The fixed nonzero modes in `ZeroPairingJoin`. Inputs are shared with the high modes.
The normalized state uses w = Xa and U = A Xu. Its T equations are derived in
ZeroJoinFixedRows and ZeroJoinFixedCommute. ZeroJoinFixedPeriod proves the two
return conditions and ZeroJoinFixedNormalize gives the uniform little-o estimate. -/

public section

namespace QS

open Set Metric Filter Topology

namespace Meridian.Fixed.Family

variable (b : Family .zero)

theorem state_small (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ b.D ε, ‖b.state 1 x‖ ≤ η * b.F ε := by
  simpa only [show (3:ℝ)/2 - 1/2 = 1 by norm_num, Real.rpow_one] using
    b.state_bound_of_zero (1/2) (by norm_num) le_rfl (fun _ p => p.state_zero) η hη

private theorem mode_y {x : E3} (hx : x ∈ b.U) :
    b.f.mode (b.f.y b.v) x b.n = b.f.mode (b.f.a b.v) x b.n +
      (b.f.L x : ℂ) * b.f.mode (b.f.u b.v) x b.n := by
  have h := coeff_add (n := b.n) (M := 1) b.reg hx b.data.unknowns.a.smooth
    (b.reg.smooth_L.mul b.data.unknowns.u.smooth)
  rw [coeff_mul (b.reg.inv_L hx)] at h
  simp only [coeff, inv_one, one_smul] at h
  exact h

theorem cartesian (η : ℝ) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ M : ℝ, (∀ z ∈ b.D ε, ∀ i, |b.v z i| ≤ M) →
      ∀ x ∈ b.D ε, ∀ i, ‖azimuthalMode b.f.o b.f.e b.v x i b.n‖ ≤ η * M := by
  obtain ⟨L,hL,hb⟩ := b.data.transfer
  obtain ⟨K,hK⟩ := b.data.slabs.compact.exists_bound_of_continuousOn
    (b.reg.smooth_L.continuousOn.mono b.data.slabs.inside)
  let w := η / L
  let δ := w / (1 + |K|)
  have hw : 0 < w := by unfold w; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (1 + |K|) * δ = w := mul_div_cancel₀ _ (by positivity)
  have hl : δ ≤ w := by nlinarith [mul_nonneg (abs_nonneg K) hδ.le]
  obtain ⟨ε₀,hε₀,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (b.state_small δ hδ)
  refine ⟨ε₀,hε₀,fun ε hε M hM x hx i => ?_⟩
  have hs : ‖b.state 1 x‖ ≤ δ * b.F ε := hh hε x hx
  have hF : 0 ≤ b.F ε := b.data.estimates.rapid.nonneg _
  have hg := mul_le_mul_of_nonneg_right hl hF
  have hu : ‖b.f.mode (b.f.u b.v) x b.n‖ ≤ δ * b.F ε := b.coord hs 2
  have hd : ‖b.f.mode (b.f.d b.v) x b.n‖ ≤ δ * b.F ε := b.coord hs 1
  have ha : ‖b.f.mode (b.f.a b.v) x b.n‖ ≤ δ * b.F ε := b.coord hs 0
  have hy : ‖b.f.mode (b.f.y b.v) x b.n‖ ≤ w * b.F ε := by
    rw [b.mode_y (b.sub ε hx)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real]
    calc _ ≤ δ * b.F ε + |K| * (δ * b.F ε) :=
            add_le_add ha (mul_le_mul ((hK x (b.data.slabs.subset ε hx)).trans
              (le_abs_self K)) hu (norm_nonneg _) (abs_nonneg _))
      _ = (1+|K|) * δ * b.F ε := by ring
      _ = _ := by rw [he]
  have hv := hb ε M hM x hx b.n w hw.le hy (hd.trans hg) (hu.trans hg) i
  rwa [show L*w = η from mul_div_cancel₀ _ hL.ne'] at hv

end Meridian.Fixed.Family

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}

variable {c r σ : ℝ}

/-- **Slabs shrink to the leaf.** From the reach of the slabs: eventually every slab lies in a
given open neighbourhood of the compact leaf. -/
theorem Meridian.eventually_subset {S C : Set E3} {D : ℝ → Set E3}
    (reach : ∃ M > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ D ε,
      ∃ z ∈ S, ‖x - z‖ ≤ M * ε ∧ segment ℝ z x ⊆ C)
    (hS : IsCompact S) {W : Set E3} (hW : IsOpen W) (hSW : S ⊆ W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), D ε ⊆ W := by
  obtain ⟨δ, hδ, hδW⟩ := hS.exists_cthickening_subset_open hW hSW
  obtain ⟨M, hM, hreach⟩ := reach
  filter_upwards [hreach, Ioo_mem_nhdsGT (show 0 < δ / M by positivity)] with ε hε hεδ x hx
  obtain ⟨z, hz, hxz, -⟩ := hε x hx
  refine hδW (mem_cthickening_of_dist_le x z δ S hz ?_)
  have h2 : M * ε < δ := by
    have := hεδ.2
    rw [lt_div_iff₀ hM] at this
    linarith
  rw [dist_eq_norm]
  linarith

/-- **Level points of the collar lie on the leaf.** A point of the closed collar on the mean
level `c` lies in every slab, hence on the closed leaf by the reach. -/
theorem Meridian.mem_of_level {S C : Set E3} {o e : E3} {Ψ : E3 → ℝ}
    (reach : ∃ M > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ joinSlab S o e Ψ c r σ ε,
      ∃ z ∈ S, ‖x - z‖ ≤ M * ε ∧ segment ℝ z x ⊆ C)
    (hS : IsClosed S) {z : E3} (hz : z ∈ cthickening r S) (hl : orbitMean o e Ψ z = c) :
    z ∈ S := by
  obtain ⟨M, hM, hreach⟩ := reach
  rw [← hS.closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨ε, hε, hεδ⟩ :=
    (hreach.and (Ioo_mem_nhdsGT (show 0 < δ / M by positivity))).exists
  obtain ⟨y, hy, hzy, -⟩ := hε z ⟨hz, by simp [hl], by simpa [hl] using hεδ.1.le⟩
  refine ⟨y, hy, ?_⟩
  have h2 : M * ε < δ := by
    have := hεδ.2
    rw [lt_div_iff₀ hM] at this
    linarith
  rw [dist_eq_norm]
  linarith

/-- Build the fixed-frequency family in either branch. The geometric inputs
are the same except for the branch condition on the central level. -/
@[expose] noncomputable def JoinSetting.fixed_family (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
    {α : ℝ → ℝ} {U : Set E3} (ha : (Meridian.reference o e Ψ α).Adapted U V Ψ s A)
    {kind : Meridian.Fixed.Branch}
    (cond : Meridian.Fixed.Conditions kind (Meridian.reference o e Ψ α)
      (cthickening r (leaf V s t₀)) U c)
    (H : Meridian.Inputs (Meridian.reference o e Ψ α) (leaf V s t₀)
      (cthickening r (leaf V s t₀)) U (joinSlab (leaf V s t₀) o e Ψ c r σ)
      (K - rotationField o e) B Ψ (currentDefect B Φ))
    (hr : 0 < r) (hσ : σ = 1 ∨ σ = -1) (n : ℤ) (hn : n ≠ 0) : Meridian.Fixed.Family kind := by
  have hS := h.band.label.compact _ h.mem
  have hint : (leaf V s t₀) ⊆ interior (cthickening r (leaf V s t₀)) :=
    (self_subset_thickening hr (leaf V s t₀)).trans (thickening_subset_interior_cthickening _ _)
  exact {
    f := Meridian.reference o e Ψ α
    v := K - rotationField o e
    H := currentDefect B Φ
    B := B
    Ψ := Ψ
    S := (leaf V s t₀)
    C := cthickening r (leaf V s t₀)
    U := U
    D := joinSlab (leaf V s t₀) o e Ψ c r σ
    c := c
    τ := σ
    n := n
    hn := hn
    side := hσ
    conditions := cond
    data := H
    slab := fun _ => rfl
    inv := fun _ _ hx => rotatePoint_mem_joinSlab h.unit h.leaf_rotates hx
    shrink := Meridian.eventually_subset H.slabs.reach hS isOpen_interior hint
    div := fun z hz => h.divergence_departure z (ha.subset hz) }

/-- The nonzero fixed modes are uniformly o(F) when the central pairing vanishes.
The reach of the slabs gives both the shrinking and the base condition. -/
theorem JoinSetting.fixed_mode (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
    {α : ℝ → ℝ} {U : Set E3} (ha : (Meridian.reference o e Ψ α).Adapted U V Ψ s A)
    (hα : α c = 0)
    (H : Meridian.Inputs (Meridian.reference o e Ψ α) (leaf V s t₀)
      (cthickening r (leaf V s t₀)) U (joinSlab (leaf V s t₀) o e Ψ c r σ)
      (K - rotationField o e) B Ψ (currentDefect B Φ))
    (hr : 0 < r) (hσ : σ = 1 ∨ σ = -1) (n : ℤ) (hn : n ≠ 0) :
    ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ M : ℝ,
      (∀ y ∈ joinSlab (leaf V s t₀) o e Ψ c r σ ε, ∀ i,
        |(K - rotationField o e) y i| ≤ M) →
      ∀ x ∈ joinSlab (leaf V s t₀) o e Ψ c r σ ε, ∀ i,
        ‖azimuthalMode o e (K - rotationField o e) x i n‖ ≤ η * M := by
  intro η hη
  let b := h.fixed_family (kind := .zero) ha (⟨hα⟩ : PLift (α c = 0)) H hr hσ n hn
  exact b.cartesian η hη

end QS
