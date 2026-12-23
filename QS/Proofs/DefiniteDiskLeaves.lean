module

public import QS.Proofs.DefiniteDiskRaw
public import QS.Proofs.DefiniteDiskLevels
import QS.Proofs.DefiniteDiskScale
import QS.Proofs.DefiniteDiskTopology
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.DefiniteDiskLocal
import QS.Proofs.DefiniteDiskConstruction
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Connected.Basic

/-! The complete small leaves of `DefiniteBoozerDisk` (statements/DefiniteBoozerDisk.md).

`exists_leaves`: a raw disk with its local core data (`RawCore`) covers the complete small leaves
after shrinking the flux interval to `[0, δ')`. The ingredients:

* `Ψ ∘ X = G(ψ)` with `ε G` strictly increasing (`DefiniteDiskLevels`);
* the signed label of `PrimitiveRanks` (`PrimitiveRank.signedLabel`): `ε(Ψ - Ψ₀) = g(s)` with
  `g` strictly increasing on `I ∩ (-∞, t₁]`, off the core in `inside t₁`;
* small flux lies in `inside t₁` (tube lemma), so each disk level `ψ = h` lies in the single leaf
  `s = t(h)`, with `t(h) = s(X(0, √(2h), 0))` strictly increasing;
* the disk image is open and the level image compact, so the level is open and closed in the
  connected leaf, hence the whole leaf;
* `t` is onto `I ∩ (-∞, t(δ'))` by the intermediate value theorem, since small flux lies in
  `inside τ'` for every `τ' ∈ I` (`shrinking` in the form `enclosed`).

`exists_raw_disk` then follows from `exists_raw_core` (`DefiniteDiskConstruction`), that is from
the open local construction `exists_local_disk`. -/

@[expose] public section

namespace QS.DefiniteDisk

open BoozerDisk
open scoped ContDiff Topology

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ ε κ : ℝ} {d : BoozerDisk}

/-- The point of the level `h` at `l = 0` on the positive `u` axis. -/
noncomputable def ray (h : ℝ) : ℝ × ℝ × ℝ := (0, (Real.sqrt (2 * h), 0))

theorem ray_mem {h : ℝ} (hh : h ∈ d.fluxes) : ray h ∈ d.domain := ⟨trivial, sqrt_mem_disk hh⟩

theorem continuous_ray : Continuous ray := by
  unfold ray
  fun_prop

theorem not_mem_core (h : IsRawDisk U B p κ d) (hc : RawCore Γ Φ K Ψ ε d) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ d.domain) (hψ : 0 < ψ y.2) : d.X y ∉ Γ := by
  rw [← hc.core]
  rintro ⟨l, hl⟩
  have h1 := ((h.fibers y hy (l, 0) (axis_mem_domain h.flux_pos l)).1 hl.symm).1
  rw [h1] at hψ
  simp [ψ, q] at hψ

theorem isFluxFunction_primitive (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (h : IsRawDisk U B p κ d)
    (hc : RawCore Γ Φ K Ψ ε d) : IsFluxFunction d (Ψ ∘ d.X) where
  differentiable y hy := by
    have hΨ : DifferentiableAt ℝ Ψ (d.X y) :=
      (hC.extended.primitive.smooth.differentiableOn (by simp)).differentiableAt
        (hF.equilibrium.isOpen.mem_nhds (h.image ⟨y, hy, rfl⟩))
    have hX : DifferentiableAt ℝ d.X y :=
      (h.smooth.differentiableOn (by simp)).differentiableAt ((isOpen_domain d).mem_nhds hy)
    exact hΨ.comp y hX
  fderiv_eq := hc.primitive

/-- **Coverage of the complete small leaves** after shrinking the flux interval. -/
theorem exists_leaves (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (hsig : HasPrimitiveSignature Γ K Ψ 2 ε)
    (h : IsRawDisk U B p κ d) (hc : RawCore Γ Φ K Ψ ε d) :
    ∃ δ', 0 < δ' ∧ δ' < d.δ ∧ RawCovers U Γ s I Φ K Ψ ε (withFlux d δ') := by
  have hε0 : ε ≠ 0 := by rcases hsig.sign with h' | h' <;> rw [h'] <;> norm_num
  -- the signed label of `PrimitiveRanks`
  obtain ⟨t₁, ht₁, g, AP, P, δ₁, -, hg, -, hu, -⟩ :=
    QS.PrimitiveRank.signedLabel U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ hC 2 ε hsig (by norm_num)
  have hu' : ∀ x ∈ inside U Γ s t₁ \ Γ, ε * (Ψ x - Ψ₀) = g (s x) := fun x hx => (hu x hx).2.2
  -- the primitive as a function of the flux
  set f := Ψ ∘ d.X with hfdef
  have hf : IsFluxFunction d f := isFluxFunction_primitive hF hC h hc
  have hmonoG := strictMonoOn_level hf hc.sign
  have hinjG := injOn_level hf hc.sign
  -- small flux lies inside t₁
  obtain ⟨η, hη, hηO⟩ := eventually_mem h hc.core isOpen_interior (hF.enclosed t₁ ht₁).2
  have hfl : ∀ y ∈ d.domain, ψ y.2 ∈ d.fluxes := fun y hy =>
    ⟨by simp only [ψ, q]; positivity, hy.2⟩
  have hpt : ∀ y ∈ d.domain, 0 < ψ y.2 → ψ y.2 < η →
      d.X y ∈ U \ Γ ∧ d.X y ∈ inside U Γ s t₁ ∧ s (d.X y) ∈ I ∩ Set.Iic t₁ ∧
        g (s (d.X y)) = ε * (levelValue f (ψ y.2) - Ψ₀) := by
    intro y hy hpos hlt
    have hU : d.X y ∈ U \ Γ := ⟨h.image ⟨y, hy, rfl⟩, not_mem_core h hc hy hpos⟩
    have hin : d.X y ∈ inside U Γ s t₁ := interior_subset (hηO y hy hlt)
    have hle : s (d.X y) ≤ t₁ := ((hin.resolve_left hU.2).2)
    have hI : s (d.X y) ∈ I := hF.label.image_eq ▸ ⟨_, hU, rfl⟩
    refine ⟨hU, hin, ⟨hI, hle⟩, ?_⟩
    rw [← hu' _ ⟨hin, hU.2⟩, ← level_eq hf hy]
    rfl
  -- the shrunk flux interval
  set δ' := min η d.δ / 2 with hδ'def
  have hmin : 0 < min η d.δ := lt_min hη h.flux_pos
  have hδ'pos : 0 < δ' := by positivity
  have hδ'η : δ' < η := by have := min_le_left η d.δ; linarith
  have hδ'δ : δ' < d.δ := by have := min_le_right η d.δ; linarith
  -- the leaf label of a level
  set t : ℝ → ℝ := fun h => s (d.X (ray h)) with htdef
  have hray : ∀ hh, 0 < hh → hh ≤ δ' →
      ray hh ∈ d.domain ∧ ψ (ray hh).2 = hh ∧ hh ∈ d.fluxes := by
    intro hh hpos hle
    have hfx : hh ∈ d.fluxes := ⟨hpos.le, by linarith⟩
    exact ⟨ray_mem hfx, psi_sqrt hpos.le, hfx⟩
  have hrayp : ∀ hh, 0 < hh → hh ≤ δ' →
      d.X (ray hh) ∈ U \ Γ ∧ t hh ∈ I ∩ Set.Iic t₁ ∧
        g (t hh) = ε * (levelValue f hh - Ψ₀) := by
    intro hh hpos hle
    obtain ⟨hm, hψ, -⟩ := hray hh hpos hle
    have := hpt _ hm (by rw [hψ]; exact hpos) (by rw [hψ]; linarith)
    rw [hψ] at this
    exact ⟨this.1, this.2.2.1, this.2.2.2⟩
  have hmono : StrictMonoOn t (Set.Ioc 0 δ') := by
    intro h₁ hh₁ h₂ hh₂ hlt
    have e1 := hrayp h₁ hh₁.1 hh₁.2
    have e2 := hrayp h₂ hh₂.1 hh₂.2
    have hG := hmonoG (hray h₁ hh₁.1 hh₁.2).2.2 (hray h₂ hh₂.1 hh₂.2).2.2 hlt
    have : g (t h₁) < g (t h₂) := by
      rw [e1.2.2, e2.2.2]
      simp only at hG
      linarith
    exact (hg.lt_iff_lt e1.2.1 e2.2.1).1 this
  -- continuity of t
  have hcont : ContinuousOn t (Set.Ioc 0 δ') := by
    have hs : ContinuousOn s (U \ Γ) := hF.label.smooth.continuousOn
    have hX : ContinuousOn (fun hh => d.X (ray hh)) (Set.Ioc 0 δ') :=
      h.smooth.continuousOn.comp continuous_ray.continuousOn
        (fun hh hh' => (hray hh hh'.1 hh'.2).1)
    exact hs.comp hX (fun hh hh' => (hrayp hh hh'.1 hh'.2).1)
  set t₀ := t δ' with ht₀def
  have ht₀ := hrayp δ' hδ'pos le_rfl
  refine ⟨δ', hδ'pos, hδ'δ, ?_⟩
  have hcore' := rawCore_withFlux hc hδ'δ.le
  refine ⟨hcore'.core, hcore'.action, hcore'.generator, hcore'.primitive, hcore'.sign,
    t₀, ht₀.2.1.1, t, hmono.mono Set.Ioo_subset_Ioc_self, ?_, ?_⟩
  · -- the leaf labels are exactly I ∩ (-∞, t₀)
    refine ⟨fun hh hh' => ⟨(hrayp hh hh'.1 hh'.2.le).2.1.1,
        hmono ⟨hh'.1, hh'.2.le⟩ ⟨hδ'pos, le_rfl⟩ hh'.2⟩,
      (hmono.mono Set.Ioo_subset_Ioc_self).injOn, ?_⟩
    rintro τ ⟨hτI, hτlt⟩
    change τ < t δ' at hτlt
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hF.label.interval_open τ hτI
    have hτ'I : τ - r / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    obtain ⟨η', hη', hη'O⟩ := eventually_mem h hc.core isOpen_interior
      (hF.enclosed (τ - r / 2) hτ'I).2
    set h₁ := min η' δ' / 2 with hh₁def
    have hmin' : 0 < min η' δ' := lt_min hη' hδ'pos
    have hh₁pos : 0 < h₁ := by positivity
    have hh₁δ' : h₁ < δ' := by have := min_le_right η' δ'; linarith
    have hh₁η' : h₁ < η' := by have := min_le_left η' δ'; linarith
    have ht₁le : t h₁ < τ := by
      obtain ⟨hm, hψ, -⟩ := hray h₁ hh₁pos hh₁δ'.le
      have hin := interior_subset (hη'O _ hm (by rw [hψ]; exact hh₁η'))
      have hU := (hrayp h₁ hh₁pos hh₁δ'.le).1
      have hle : t h₁ ≤ τ - r / 2 := (hin.resolve_left hU.2).2
      linarith
    have hIcc : Set.Icc h₁ δ' ⊆ Set.Ioc 0 δ' := fun x hx => ⟨by linarith [hx.1], hx.2⟩
    obtain ⟨hh, hhI, hht⟩ := intermediate_value_Icc hh₁δ'.le (hcont.mono hIcc)
      ⟨ht₁le.le, hτlt.le⟩
    refine ⟨hh, ⟨by linarith [hhI.1], lt_of_le_of_ne hhI.2 ?_⟩, hht⟩
    rintro rfl
    exact absurd hht (ne_of_lt hτlt).symm
  · -- each disk level is a whole leaf
    intro hh hh0
    have hh' : hh ∈ Set.Ioo 0 δ' := hh0
    have hfx := (hray hh hh'.1 hh'.2.le).2.2
    have hlevel : (withFlux d δ').X '' {y ∈ (withFlux d δ').domain | ψ y.2 = hh} =
        d.X '' {y ∈ d.domain | ψ y.2 = hh} := by
      congr 1
      ext y
      constructor
      · rintro ⟨hy, hψ⟩
        exact ⟨domain_withFlux_subset hδ'δ.le hy, hψ⟩
      · rintro ⟨hy, hψ⟩
        refine ⟨⟨trivial, ?_⟩, hψ⟩
        show ψ y.2 < δ'
        rw [hψ]
        exact hh'.2
    rw [hlevel]
    set T := d.X '' {y ∈ d.domain | ψ y.2 = hh} with hTdef
    have hTsub : T ⊆ leaf (U \ Γ) s (t hh) := by
      rintro _ ⟨y, ⟨hy, hψ⟩, rfl⟩
      have e := hpt y hy (by rw [hψ]; exact hh'.1) (by rw [hψ]; linarith [hh'.2])
      refine ⟨e.1, ?_⟩
      have e2 := hrayp hh hh'.1 hh'.2.le
      rw [hψ] at e
      exact hg.injOn e.2.2.1 e2.2.1 (e.2.2.2.trans e2.2.2.symm)
    -- points of the leaf in the disk image lie on the level
    have hC1 : ∀ x ∈ leaf (U \ Γ) s (t hh), x ∈ d.X '' d.domain → x ∈ T := by
      rintro x ⟨hxU, hxs⟩ ⟨y, hy, rfl⟩
      have e2 := hrayp hh hh'.1 hh'.2.le
      have hin : d.X y ∈ inside U Γ s t₁ := Or.inr ⟨hxU, by rw [hxs]; exact e2.2.1.2⟩
      have hval : ε * (Ψ (d.X y) - Ψ₀) = ε * (levelValue f hh - Ψ₀) := by
        rw [hu' _ ⟨hin, hxU.2⟩, hxs, e2.2.2]
      have hval' : f y = levelValue f hh := by
        have := mul_left_cancel₀ hε0 hval
        show Ψ (d.X y) = _
        linarith
      rw [level_eq hf hy] at hval'
      exact ⟨y, ⟨hy, hinjG (hfl y hy) hfx hval'⟩, rfl⟩
    have hL := hF.label.connected (t hh) (hrayp hh hh'.1 hh'.2.le).2.1.1
    have hTclosed : IsClosed T := (isCompact_level h (by linarith [hh'.2] : hh < d.δ)).isClosed
    have hTX : T ⊆ d.X '' d.domain := Set.image_mono (fun y hy => hy.1)
    have hrayT : d.X (ray hh) ∈ T := by
      obtain ⟨hm, hψ, -⟩ := hray hh hh'.1 hh'.2.le
      exact ⟨ray hh, ⟨hm, hψ⟩, rfl⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hL.isPreconnected (d.X '' d.domain) Tᶜ
        (isOpen_image h) hTclosed.isOpen_compl
        (fun x _ => by
          by_cases hxT : x ∈ T
          · exact Or.inl (hTX hxT)
          · exact Or.inr hxT)
        (by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hxL, hxX, hxT⟩
          exact hxT (hC1 x hxL hxX)) with hsub | hsub
    · exact Set.Subset.antisymm hTsub (fun x hx => hC1 x hx (hsub hx))
    · exact absurd hrayT (hsub (hTsub hrayT))

/-- The raw disk of `DefiniteBoozerDisk` with its complete small leaves, from the local construction. -/
theorem exists_raw_disk :
    ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
      IsAngularFilling U Γ B p s I →
        ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ ε : ℝ),
          HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
          HasPrimitiveSignature Γ K Ψ 2 ε →
            ∃ (κ : ℝ) (d : BoozerDisk), 0 < κ ∧ IsRawDisk U B p κ d ∧
              RawCovers U Γ s I Φ K Ψ ε d := by
  intro U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ ε hC hsig
  obtain ⟨κ, d, hκ, h, hc⟩ := exists_raw_core U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ ε hC hsig
  obtain ⟨δ', hδ'pos, hδ'lt, hcov⟩ := exists_leaves hF hC hsig h hc
  exact ⟨κ, withFlux d δ', hκ, isRawDisk_withFlux h hδ'pos hδ'lt.le, hcov⟩

end QS.DefiniteDisk
