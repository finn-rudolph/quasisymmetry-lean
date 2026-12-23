module

public import QS.Proofs.ZeroJoinEstimates
import QS.Proofs.ZeroJoinFacts
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Thickening

/-! `ZeroPairingJoin` (`statements/ZeroPairingJoin.md`). The slabs shrink to the
joining leaf.

In a thin closed thickening of `S`, the level `{ψ = c}` of the rotation average is exactly
`S`: a rotation orbit through a point off `S` never meets `S` (`S` is invariant), so along it
`s ≠ t₀`; near `t₀` the radial primitive is strictly monotone (`a(t₀) ≠ 0`), so `Ψ - c` has
one strict sign along the orbit and its average is not zero. By compactness the slabs `D_ε`
then lie in any given neighbourhood of `S` for small `ε`. This is the geometric input
"`D_ε` shrinks to `S`" of the zero mode and of `F_ε → 0`. -/

public section

namespace QS

open Set Metric Real Filter Topology

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}

/-- Near `t₀` the radial primitive is injective. -/
theorem JoinSetting.exists_radial_injOn (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) :
    ∃ δ > 0, ∃ ψr : ℝ → ℝ, (∀ x ∈ V, Ψ x = ψr (s x)) ∧ InjOn ψr (ball t₀ δ) := by
  obtain ⟨ψr, -, hψd, hΨ⟩ := h.action.radial
  have hI : I ∈ 𝓝 t₀ := h.band.label.interval_open.mem_nhds h.mem
  have ha : ContinuousAt a t₀ := h.action.speed_smooth.continuousOn.continuousAt hI
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ I ∧ a t ≠ 0 :=
    (Filter.eventually_of_mem hI fun t ht => ht).and (ha.eventually_ne h.speed)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, ψr, hΨ, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩
  by_contra hne
  have key : ∀ u w : ℝ, u ∈ ball t₀ δ → w ∈ ball t₀ δ → u < w → ψr u = ψr w → False := by
    intro u w hu hw huw hψ
    have hsub : Icc u w ⊆ ball t₀ δ := (convex_ball t₀ δ).ordConnected.out hu hw
    have hd : ∀ y ∈ Icc u w, HasDerivAt ψr (a y) y := fun y hy => hψd y (hball (hsub hy)).1
    obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero huw
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt) hψ
      (fun y hy => hd y (Ioo_subset_Icc_self hy))
    exact (hball (hsub (Ioo_subset_Icc_self hξ))).2 hξ0
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key t₁ t₂ ht₁ ht₂ hlt heq
  · exact key t₂ t₁ ht₂ ht₁ hlt heq.symm

/-- **The level `ψ = c` near `S` is `S`.** -/
theorem JoinSetting.orbitMean_level (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
    {c : ℝ} (hc : ∀ x ∈ leaf V s t₀, Ψ x = c) :
    ∃ r₀ > 0, cthickening r₀ (leaf V s t₀) ⊆ V ∧
      ∀ x ∈ cthickening r₀ (leaf V s t₀), orbitMean o e Ψ x = c → x ∈ leaf V s t₀ := by
  set S := leaf V s t₀ with hSdef
  have hV : IsOpen V := h.band.label.isOpen
  have hSinv : ∀ x ∈ S, ∀ φ, rotatePoint o e φ x ∈ S := rotatePoint_mem_leaf h.action.action
    h.unit h.action.label_invariant (eqOn_of_matchesRotationToAllOrders h.flat)
  obtain ⟨δ, hδ, ψr, hΨ, hinj⟩ := h.exists_radial_injOn
  have hscont : ContinuousOn s V := h.band.label.smooth.continuousOn
  have hU : IsOpen (V ∩ s ⁻¹' ball t₀ δ) := hscont.isOpen_inter_preimage hV isOpen_ball
  have hSU : S ⊆ V ∩ s ⁻¹' ball t₀ δ := fun x hx => ⟨hx.1, by
    simp only [mem_preimage, hx.2, mem_ball, dist_self, hδ]⟩
  obtain ⟨r₀, hr₀, hr₀U⟩ :=
    (h.band.label.compact t₀ h.mem).exists_cthickening_subset_open hU hSU
  refine ⟨r₀, hr₀, fun x hx => (hr₀U hx).1, fun x hx hψ => ?_⟩
  by_contra hxS
  -- the rotation orbit of `x` stays in the thickening and off `S`
  have horb : ∀ u, rotatePoint o e u x ∈ cthickening r₀ S := fun u =>
    rotatePoint_mem_cthickening h.unit hSinv hx u
  have hoff : ∀ u, rotatePoint o e u x ∉ S := by
    intro u hu
    apply hxS
    have := hSinv _ hu (-u)
    rwa [← rotatePoint_add h.unit, neg_add_cancel, rotatePoint_zero] at this
  have hc0 : ψr t₀ = c := by
    obtain ⟨y, hyV, hyt⟩ := h.band.label.image_eq.symm ▸ h.mem
    rw [← hc y ⟨hyV, hyt⟩, hΨ y hyV, hyt]
  -- `Ψ - c` along the orbit never vanishes
  set g : ℝ → ℝ := fun u => Ψ (rotatePoint o e u x) - c with hg
  have hne : ∀ u, g u ≠ 0 := by
    intro u hu
    have hyU := hr₀U (horb u)
    have hy := hΨ _ hyU.1
    have : ψr (s (rotatePoint o e u x)) = ψr t₀ := by
      rw [← hy, hc0]; exact sub_eq_zero.1 hu
    have hst := hinj hyU.2 (mem_ball_self hδ) this
    exact hoff u ⟨hyU.1, hst⟩
  have hΨT : Continuous fun u => Ψ (rotatePoint o e u x) :=
    h.action.primitive.smooth.continuousOn.comp_continuous
      (continuous_rotatePoint_angle o e x) fun u => (hr₀U (horb u)).1
  have hgc : Continuous g := hΨT.sub continuous_const
  -- one strict sign on `[0, 2π]`
  have hsign : (∀ u, 0 < g u) ∨ (∀ u, g u < 0) := by
    rcases lt_or_gt_of_ne (hne 0) with h0 | h0
    · right
      intro u
      by_contra hu
      push Not at hu
      obtain ⟨w, -, hw⟩ := intermediate_value_uIcc (a := 0) (b := u) hgc.continuousOn
        (show (0 : ℝ) ∈ uIcc (g 0) (g u) from mem_uIcc.2 (Or.inl ⟨h0.le, hu⟩))
      exact hne w hw
    · left
      intro u
      by_contra hu
      push Not at hu
      obtain ⟨w, -, hw⟩ := intermediate_value_uIcc (a := 0) (b := u) hgc.continuousOn
        (show (0 : ℝ) ∈ uIcc (g 0) (g u) from mem_uIcc.2 (Or.inr ⟨hu, h0.le⟩))
      exact hne w hw
  have hmean : orbitMean o e Ψ x - c = (2 * π)⁻¹ * ∫ u in (0 : ℝ)..2 * π, g u := by
    simp only [hg]
    rw [intervalIntegral.integral_sub (hΨT.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, orbitMean, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt two_pi_pos), one_mul]
  rw [hψ, sub_self] at hmean
  have hpos : (0 : ℝ) < 2 * π := two_pi_pos
  rcases hsign with hp | hn
  · have := intervalIntegral.intervalIntegral_pos_of_pos_on (hgc.intervalIntegrable _ _)
      (fun u _ => hp u) hpos
    have : (0 : ℝ) < (2 * π)⁻¹ * ∫ u in (0 : ℝ)..2 * π, g u := by positivity
    linarith
  · have := intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun u => -g u)
      ((hgc.neg).intervalIntegrable 0 (2 * π)) (fun u _ => neg_pos.2 (hn u)) hpos
    rw [intervalIntegral.integral_neg] at this
    have : (0 : ℝ) < (2 * π)⁻¹ * -∫ u in (0 : ℝ)..2 * π, g u := by positivity
    linarith

/-- **The slabs shrink to `S`.** For every small collar radius and either side, the slabs
`D_ε` lie in any given open neighbourhood of `S` once `ε` is small. -/
theorem JoinSetting.joinSlab_subset (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
    {c : ℝ} (hc : ∀ x ∈ leaf V s t₀, Ψ x = c) :
    ∃ r₀ > 0, cthickening r₀ (leaf V s t₀) ⊆ V ∧ ∀ r ∈ Ioc 0 r₀, ∀ τ : ℝ,
      (τ = 1 ∨ τ = -1) → ∀ U : Set E3, IsOpen U → leaf V s t₀ ⊆ U →
        ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁, joinSlab (leaf V s t₀) o e Ψ c r τ ε ⊆ U := by
  set S := leaf V s t₀ with hSdef
  obtain ⟨r₁, hr₁, hr₁V, hlevel⟩ := h.orbitMean_level hc
  have hSinv : ∀ x ∈ S, ∀ φ, rotatePoint o e φ x ∈ S := rotatePoint_mem_leaf h.action.action
    h.unit h.action.label_invariant (eqOn_of_matchesRotationToAllOrders h.flat)
  have hcont := continuousOn_orbitMean h.unit h.action.primitive.smooth.continuousOn hSinv hr₁V
  refine ⟨r₁ / 2, by positivity, (cthickening_mono (by linarith) S).trans hr₁V,
    fun r hr τ hτ U hUo hSU => ?_⟩
  have hsub : cthickening r S ⊆ thickening r₁ S :=
    cthickening_subset_thickening' hr₁ (by linarith [hr.2]) S
  have hτ1 : |τ| = 1 := by rcases hτ with rfl | rfl <;> simp
  set C' := cthickening r S ∩ Uᶜ with hC'
  have hC'c : IsCompact C' :=
    (h.band.label.compact t₀ h.mem).cthickening.inter_right hUo.isClosed_compl
  rcases C'.eq_empty_or_nonempty with hem | hne
  · refine ⟨1, one_pos, fun ε _ x hx => ?_⟩
    by_contra hxU
    have : x ∈ C' := ⟨hx.1, hxU⟩
    rw [hem] at this
    exact this
  · have hgc : ContinuousOn (fun x => |orbitMean o e Ψ x - c|) C' :=
      ((hcont.mono fun x (hx : x ∈ C') => hsub hx.1).sub continuousOn_const).abs
    obtain ⟨x₁, hx₁, hmin⟩ := hC'c.exists_isMinOn hne hgc
    have hm : 0 < |orbitMean o e Ψ x₁ - c| := by
      refine abs_pos.2 fun h0 => hx₁.2 (hSU (hlevel x₁ ?_ (sub_eq_zero.1 h0)))
      exact cthickening_mono (by linarith [hr.2]) S hx₁.1
    refine ⟨|orbitMean o e Ψ x₁ - c| / 2, by positivity, fun ε hε x hx => ?_⟩
    by_contra hxU
    have hle : |orbitMean o e Ψ x₁ - c| ≤ |orbitMean o e Ψ x - c| := hmin ⟨hx.1, hxU⟩
    have h1 : |orbitMean o e Ψ x - c| ≤ ε := by
      have := abs_le.2 ⟨by linarith [hx.2.1, hε.1], hx.2.2⟩
      rwa [abs_mul, hτ1, one_mul] at this
    linarith [hε.2]

end QS
