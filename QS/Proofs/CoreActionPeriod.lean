module

public import QS.Defs.CoreAction
import QS.Lib.Vector3
import QS.Proofs.AxialStrength
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.AxialStrengthCore
import QS.Proofs.AxialStrengthFlow
import QS.Proofs.CoreActionCongr
import QS.Proofs.CoreActionDense
import QS.Proofs.CoreActionAxis
import QS.Proofs.CoreActionReturn
import QS.Proofs.CoreActionRatio
import QS.Proofs.CoreActionNormal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue

/-! The pairing across the core, from the dynamical step `exists_smooth_period`
(`CoreActionReturn`).

Near the core `V = (B + ∇ρ × B)/F` is smooth (`normalized_generator`), `K = A(s) V` off the core
and `V = B/F₀` on it. So the axis is a periodic orbit of `V` of least period `L F₀`, the orbit of
`y` off the core is `t ↦ Φ(t/A(s y)) y`, periodic with least period `2π|A(s y)|` by freeness, and
`F = |B|²` is `V`-invariant (`KF = 0` off the core, `BF = 0` on it) with `dF ≠ 0` at a curved
point. The smooth extension of the period, divided by `2π` and signed, is the pairing. -/

public section

namespace QS.CoreAction

open Set Filter Topology
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-- A continuous function without zeros on an order-connected set of reals has a constant sign. -/
theorem exists_sign_of_ne_zero {J : Set ℝ} (hJ : J.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f J) (h0 : ∀ t ∈ J, f t ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ J, f t = σ * |f t| := by
  by_cases hpos : ∃ t ∈ J, 0 < f t
  · obtain ⟨t₀, ht₀, hp⟩ := hpos
    refine ⟨1, Or.inl rfl, fun t ht => ?_⟩
    rcases lt_or_gt_of_ne (h0 t ht) with hneg | hp'
    · exfalso
      have hsub := hJ.uIcc_subset ht₀ ht
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (hf.mono hsub)
        (show (0 : ℝ) ∈ uIcc (f t₀) (f t) from mem_uIcc.2 (Or.inr ⟨hneg.le, hp.le⟩))
      exact h0 u (hsub hu) hu0
    · rw [abs_of_pos hp', one_mul]
  · simp only [not_exists, not_and, not_lt] at hpos
    refine ⟨-1, Or.inr rfl, fun t ht => ?_⟩
    rw [abs_of_neg (lt_of_le_of_ne (hpos t ht) (h0 t ht)), neg_one_mul, neg_neg]

/-- The pairing profile extends smoothly across the core, and on the axis,
parametrized in magnetic time with least period `L`, `2π |Ã| = L F₀`: the action winds once along
the core. From `exists_smooth_period`. -/
theorem exists_core_pairing_extension (hF : IsAngularFilling U Γ B p s I)
    (hR : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) :
    ∃ (N : Set E3) (Ã : E3 → ℝ), IsOpen N ∧ Γ ⊆ N ∧ N ⊆ U ∧ ContDiffOn ℝ ∞ Ã N ∧
      (∀ y ∈ N \ Γ, Ã y = A (s y)) ∧
      ∃ (γ : ℝ → E3) (L : ℝ), IsClosedCurve γ L ∧ Set.range γ = Γ ∧
        (∀ t : ℝ, deriv γ t = B (γ t)) ∧
        ∀ x ∈ Γ, 2 * Real.pi * |Ã x| = L * strengthSq B x := by
  obtain ⟨⟨F₀, hax⟩, -⟩ := QS.AxialStrength.proof U Γ B p s I hF Φ K Ψ A a hR
  have hU := hF.equilibrium.isOpen
  have hV := isOpen_diff_core hF
  obtain ⟨N₁, ρ, R, hN₁, hΓN₁, hN₁U, hρ, hρR⟩ := exists_core_ratio_primitive hF hR
  obtain ⟨hVs, hKV, hVΓ⟩ := normalized_generator hF hR hN₁ hΓN₁ hN₁U hρ hρR
  obtain ⟨V, hVdef⟩ : ∃ V : E3 → E3,
      V = fun y => (strengthSq B y)⁻¹ • (B y + cross (gradient ρ y) (B y)) := ⟨_, rfl⟩
  rw [← hVdef] at hVs
  have hKV' : ∀ y ∈ N₁ \ Γ, K y = A (s y) • V y := fun y hy => by
    rw [hVdef]
    exact hKV y hy
  have hVΓ' : ∀ y ∈ Γ, V y = F₀⁻¹ • B y := fun y hy => by
    rw [hVdef]
    simp only
    rw [hVΓ y hy, hax.strength_eq y hy]
  -- the neighbourhood: the core and the leaves below `t₃`
  obtain ⟨t₃, ht₃, hsub₃⟩ := hF.shrinking N₁ hN₁ hΓN₁
  obtain ⟨t₄, ht₄, ht₄₃⟩ := Axial.exists_lt_mem hF ht₃
  obtain ⟨N, hNdef⟩ : ∃ N : Set E3,
      N = interior (inside U Γ s t₄) ∪ ((U \ Γ) ∩ s ⁻¹' Iio t₃) := ⟨_, rfl⟩
  have hNo : IsOpen N := by
    rw [hNdef]
    exact isOpen_interior.union (hF.label.smooth.continuousOn.isOpen_inter_preimage hV isOpen_Iio)
  have hΓN : Γ ⊆ N := fun x hx => by
    rw [hNdef]
    exact Or.inl ((hF.enclosed t₄ ht₄).2 hx)
  have hNoff : ∀ y ∈ N, y ∉ Γ → y ∈ U \ Γ ∧ s y < t₃ := by
    intro y hy hyΓ
    rw [hNdef] at hy
    rcases hy with hy | hy
    · have h := (interior_subset hy : y ∈ inside U Γ s t₄).resolve_left hyΓ
      exact ⟨h.1, lt_of_le_of_lt h.2 ht₄₃⟩
    · exact ⟨hy.1, hy.2⟩
  have hNN₁ : N ⊆ N₁ := fun y hy => by
    by_cases hyΓ : y ∈ Γ
    · exact hΓN₁ hyΓ
    · obtain ⟨hyU, hys⟩ := hNoff y hy hyΓ
      exact hsub₃ (Or.inr ⟨hyU, hys.le⟩)
  have hNU : N ⊆ U := hNN₁.trans hN₁U
  have hoffN : ∀ y ∈ U \ Γ, s y < t₃ → y ∈ N := fun y hy hys => by
    rw [hNdef]
    exact Or.inr ⟨hy, hys⟩
  have hA0 : ∀ y ∈ N, y ∉ Γ → A (s y) ≠ 0 := fun y hy hyΓ => (hρR y ⟨hNN₁ hy, hyΓ⟩).1
  -- the axis as an orbit of `V`
  obtain ⟨-, γ, L, hγ, hrange, hder⟩ := hF.axis
  have hF₀ := hax.positive
  have hγd : ∀ u, HasDerivAt γ (B (γ u)) u := fun u => by
    rw [← hder u]
    exact ((hγ.contDiff.differentiable one_ne_zero) u).hasDerivAt
  have hγΓ : ∀ u, γ u ∈ Γ := fun u => hrange ▸ mem_range_self u
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ → E3, c = fun t => γ (t / F₀) := ⟨_, rfl⟩
  have hc : ∀ t, HasDerivAt c (V (c t)) t := fun t => by
    rw [hcdef]
    show HasDerivAt (fun t => γ (t / F₀)) (V (γ (t / F₀))) t
    have h := (hγd (t / F₀)).scomp t ((hasDerivAt_id' t).div_const F₀)
    refine h.congr_deriv ?_
    rw [hVΓ' _ (hγΓ _), one_div]
  have hper : Function.Periodic c (L * F₀) := fun t => by
    rw [hcdef]
    show γ ((t + L * F₀) / F₀) = γ (t / F₀)
    rw [add_div, mul_div_cancel_right₀ _ hF₀.ne']
    exact hγ.periodic _
  have hinj : InjOn c (Ico 0 (L * F₀)) := by
    intro u hu v hv huv
    have hu' : u / F₀ ∈ Ico 0 L :=
      ⟨div_nonneg hu.1 hF₀.le, (div_lt_iff₀ hF₀).2 hu.2⟩
    have hv' : v / F₀ ∈ Ico 0 L :=
      ⟨div_nonneg hv.1 hF₀.le, (div_lt_iff₀ hF₀).2 hv.2⟩
    rw [hcdef] at huv
    exact (div_left_inj₀ hF₀.ne').1 (hγ.injOn hu' hv' huv)
  have hrc : range c = Γ := by
    rw [← hrange, hcdef]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t / F₀, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u * F₀, by simp only; rw [mul_div_cancel_right₀ _ hF₀.ne']⟩
  -- the strength is a first integral, noncritical at a curved point
  have hFV : ∀ y ∈ N, fderiv ℝ (strengthSq B) y (V y) = 0 := by
    intro y hy
    by_cases hyΓ : y ∈ Γ
    · rw [hVΓ' y hyΓ, map_smul, Axial.field_strength_eq_zero_on_axis hF hR y hyΓ, smul_zero]
    · have hyU : y ∈ U \ Γ := ⟨hNU hy, hyΓ⟩
      have hVK : V y = (A (s y))⁻¹ • K y := by
        rw [hKV' y ⟨hNN₁ hy, hyΓ⟩, smul_smul, inv_mul_cancel₀ (hA0 y hy hyΓ), one_smul]
      rw [hVK, map_smul, hR.strength_deriv y hyU, smul_zero]
  have hdF : ∃ x ∈ range c, fderiv ℝ (strengthSq B) x ≠ 0 := by
    obtain ⟨x, hx, hκ⟩ := hax.curved
    refine ⟨x, hrc ▸ hx, fun h0 => ?_⟩
    have hg := gradient_eq_zero_of_fderiv_eq_zero h0
    rw [hax.gradient_eq x hx] at hg
    rcases smul_eq_zero.1 hg with h | h
    · linarith
    · rw [h, norm_zero] at hκ
      exact lt_irrefl 0 hκ
  -- the orbits off the core and their periods
  have hsI : ∀ y ∈ U \ Γ, s y ∈ I := fun y hy => hF.label.image_eq ▸ mem_image_of_mem s hy
  have hTc : ContinuousOn (fun y => 2 * Real.pi * |A (s y)|) (N \ range c) := by
    rw [hrc]
    refine continuousOn_const.mul (ContinuousOn.abs ?_)
    exact hR.pairing_smooth.continuousOn.comp
      (hF.label.smooth.continuousOn.mono fun y hy => ⟨hNU hy.1, hy.2⟩)
      fun y hy => hsI y ⟨hNU hy.1, hy.2⟩
  have horb : ∀ y ∈ N \ range c, 0 < 2 * Real.pi * |A (s y)| ∧ Φ (0 / A (s y)) y = y ∧
      (∀ t, Φ (t / A (s y)) y ∈ N \ range c ∧
        HasDerivAt (fun t => Φ (t / A (s y)) y) (V (Φ (t / A (s y)) y)) t) ∧
      ∀ t, Φ (t / A (s y)) y = y ↔ ∃ k : ℤ, t = k * (2 * Real.pi * |A (s y)|) := by
    intro y hy
    rw [hrc] at hy
    obtain ⟨hyU, hys⟩ := hNoff y hy.1 hy.2
    have hA := hA0 y hy.1 hy.2
    refine ⟨by positivity, by rw [zero_div]; exact hR.action.zero y hyU, fun t => ?_,
      fun t => ?_⟩
    · have hmem := IsFreeCircleAction.mapsTo hR.action (t / A (s y)) hyU
      have hsΦ : s (Φ (t / A (s y)) y) = s y := hR.label_invariant y hyU _
      have hmN : Φ (t / A (s y)) y ∈ N := hoffN _ hmem (by rw [hsΦ]; exact hys)
      refine ⟨⟨hmN, hrc.symm ▸ hmem.2⟩, ?_⟩
      have hv := (hR.action.velocity y hyU (t / A (s y))).scomp t
        ((hasDerivAt_id' t).div_const (A (s y)))
      refine hv.congr_deriv ?_
      rw [hKV' _ ⟨hNN₁ hmN, hmem.2⟩, hsΦ, smul_smul, one_div, inv_mul_cancel₀ hA, one_smul]
    · show Φ (t / A (s y)) y = y ↔ _
      rw [hR.action.free y hyU]
      constructor
      · rintro ⟨k, hk⟩
        rw [sub_zero, div_eq_iff hA] at hk
        rcases lt_or_gt_of_ne hA with hneg | hpos
        · refine ⟨-k, ?_⟩
          rw [hk, abs_of_neg hneg]
          push_cast
          ring
        · refine ⟨k, ?_⟩
          rw [hk, abs_of_pos hpos]
          ring
      · rintro ⟨k, hk⟩
        rcases lt_or_gt_of_ne hA with hneg | hpos
        · refine ⟨-k, ?_⟩
          rw [sub_zero, div_eq_iff hA, hk, abs_of_neg hneg]
          push_cast
          ring
        · refine ⟨k, ?_⟩
          rw [sub_zero, div_eq_iff hA, hk, abs_of_pos hpos]
          ring
  -- orbits starting near the core stay near it
  have hstab : ∀ W : Set E3, IsOpen W → range c ⊆ W → ∃ W' : Set E3, IsOpen W' ∧
      range c ⊆ W' ∧ ∀ y ∈ W' ∩ N, y ∉ range c → ∀ t, Φ (t / A (s y)) y ∈ W := by
    intro W hW hcW
    rw [hrc] at hcW ⊢
    obtain ⟨t₅, ht₅, hsub₅⟩ := hF.shrinking W hW hcW
    refine ⟨interior (inside U Γ s t₅), isOpen_interior, (hF.enclosed t₅ ht₅).2,
      fun y hy hyΓ t => hsub₅ (Or.inr ⟨IsFreeCircleAction.mapsTo hR.action _ ⟨hNU hy.2, hyΓ⟩, ?_⟩)⟩
    rw [hR.label_invariant y ⟨hNU hy.2, hyΓ⟩]
    exact ((interior_subset hy.1 : y ∈ inside U Γ s t₅).resolve_left hyΓ).2
  -- the smooth period
  obtain ⟨N', T', hN', hcN', hN'N, hT's, hT'T, hT'0⟩ := exists_smooth_period N V
    (strengthSq B) (fun y => 2 * Real.pi * |A (s y)|) (fun t y => Φ (t / A (s y)) y) c (L * F₀)
    hNo (hVs.mono hNN₁) ((Axial.contDiffOn_strengthSq hF).mono hNU) (mul_pos hγ.period_pos hF₀)
    hc hper hinj (hrc ▸ hΓN) hFV hdF hTc horb hstab
  -- the sign of the pairing near the core
  have hJ : (I ∩ Iio t₃).OrdConnected := hF.label.interval_connected.inter ordConnected_Iio
  have hAJ : ∀ t ∈ I ∩ Iio t₃, A t ≠ 0 := by
    intro t ht
    have : t ∈ s '' (U \ Γ) := hF.label.image_eq.symm ▸ ht.1
    obtain ⟨y, hy, rfl⟩ := this
    exact hA0 y (hoffN y hy ht.2) hy.2
  obtain ⟨σ, hσ, hσA⟩ := exists_sign_of_ne_zero hJ
    (hR.pairing_smooth.continuousOn.mono inter_subset_left) hAJ
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨N', fun x => σ / (2 * Real.pi) * T' x, hN', hrc ▸ hcN', hN'N.trans hNU,
    contDiffOn_const.mul hT's, fun y hy => ?_, γ, L, hγ, hrange, hder, fun x hx => ?_⟩
  · have hyc : y ∉ range c := hrc.symm ▸ hy.2
    obtain ⟨hyU, hys⟩ := hNoff y (hN'N hy.1) hy.2
    show σ / (2 * Real.pi) * T' y = A (s y)
    rw [hT'T y ⟨hy.1, hyc⟩]
    calc σ / (2 * Real.pi) * (2 * Real.pi * |A (s y)|) = σ * |A (s y)| := by field_simp
      _ = A (s y) := (hσA (s y) ⟨hsI y hyU, hys⟩).symm
  · show 2 * Real.pi * |σ / (2 * Real.pi) * T' x| = L * strengthSq B x
    rw [hT'0 x (hrc ▸ hx), hax.strength_eq x hx, abs_mul, abs_div, hσabs,
      abs_of_pos hpi, abs_of_pos (mul_pos hγ.period_pos hF₀)]
    field_simp

end QS.CoreAction
