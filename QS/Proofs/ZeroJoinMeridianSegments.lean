module

public import QS.Proofs.ZeroJoinMeridianCollar
public import QS.Proofs.JoinInterpolation
import QS.Proofs.ZeroJoinShrink
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Module

/-! Uniform straight segments on the two closed slabs. Near a point of the central torus a whole
ball of directions around X has flux speeds in (1/2,2). Move toward the longer end of the
interval, reversing **all** these directions together when needed. This includes both
boundaries. No coordinates or flow maps are needed to interpolate spatial derivatives. -/

@[expose] public section

namespace QS.Meridian

open Set Metric Filter Topology
open scoped ContDiff

/-- Common domain, flatness and interpolation geometry. C is a fixed compact
subset of the open set U. D ε is allowed to have boundary. -/
structure Slabs (S C U : Set E3) (D : ℝ → Set E3) : Prop where
  isOpen : IsOpen U
  compact : IsCompact C
  inside : C ⊆ U
  subset : ∀ ε, D ε ⊆ C
  reach : ∃ M > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ D ε,
    ∃ z ∈ S, ‖x - z‖ ≤ M * ε ∧ segment ℝ z x ⊆ C
  cone : JoinInterpolation.Cone D

private theorem segment_param {x v : E3} {t : ℝ} {C : Set E3}
    (hp : ∀ θ ∈ Icc (0 : ℝ) 1, x + (θ * t) • v ∈ C) :
    segment ℝ x (x + t • v) ⊆ C := by
  rw [segment_eq_image']
  rintro _ ⟨θ, hθ, rfl⟩
  simpa only [add_sub_cancel_left, smul_smul] using hp θ hθ

private theorem slope_bounds {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, ∃ d ∈ Ioo (1 / 2 : ℝ) 2, HasDerivAt g d t) :
    (b - a) / 2 ≤ g b - g a ∧ g b - g a ≤ 2 * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hder : ∀ t ∈ Icc a b, HasDerivAt g (deriv g t) t := by
    intro t ht
    obtain ⟨d, -, hg⟩ := hd t ht
    rwa [hg.deriv]
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
    (fun _ hy => (hder _ hy).continuousAt.continuousWithinAt)
    (fun _ hy => hder _ (Ioo_subset_Icc_self hy))
  obtain ⟨d, ⟨hd₁, hd₂⟩, hg⟩ := hd t (Ioo_subset_Icc_self ht)
  rw [← hg.deriv, he, lt_div_iff₀ (sub_pos.mpr hlt)] at hd₁
  rw [← hg.deriv, he, div_lt_iff₀ (sub_pos.mpr hlt)] at hd₂
  constructor <;> linarith

/-- A uniform neighbourhood of the compact set of triples (z,0,0).
The parameters are the starting point, the signed time and the perturbation. -/
theorem Regular.straight_segments {f : Meridian} {U S : Set E3} (h : f.Regular U)
    (hS : IsCompact S) {r : ℝ} (hr : 0 < r) (hu : cthickening r S ⊆ U) :
    ∃ δ > 0, ∀ x ∈ thickening δ S, ∀ w : E3, ‖w‖ ≤ δ → ∀ t : ℝ, |t| ≤ δ →
      x + t • (f.X x + w) ∈ cthickening r S ∧
      ∃ d ∈ Ioo (1 / 2 : ℝ) 2, HasDerivAt (fun s : ℝ => f.ψ (x + s • (f.X x + w))) d t := by
  let v := fun q : E3 × ℝ × E3 => f.X q.1 + q.2.2
  let p := fun q : E3 × ℝ × E3 => q.1 + q.2.1 • v q
  let G := fun q => fderiv ℝ f.ψ (p q) (v q)
  let W := {q | p q ∈ thickening r S ∧ G q ∈ Ioo (1 / 2 : ℝ) 2}
  let j := fun z : E3 => (z, (0 : ℝ), (0 : E3))
  have hin : thickening r S ⊆ U := (thickening_subset_cthickening r S).trans hu
  have hW : j '' S ⊆ interior W := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := self_subset_thickening hr S hz
    have hzU := h.isOpen.mem_nhds (hin hz')
    have hzX : ContinuousAt f.X (j z).1 := h.smooth_X.continuousOn.continuousAt hzU
    have hv : ContinuousAt v (j z) :=
      (hzX.comp (continuousAt_fst (p := j z))).add (continuousAt_snd.comp continuousAt_snd)
    have hp : ContinuousAt p (j z) :=
      continuousAt_fst.add ((continuousAt_fst.comp continuousAt_snd).smul hv)
    have he : p (j z) = z := by simp [p, j]
    have hg : ContinuousAt G (j z) :=
      ((h.smooth.continuousOn_fderiv_of_isOpen h.isOpen (by simp)).continuousAt
        (by rw [he]; exact hzU) |>.comp hp).clm_apply hv
    have h1 : G (j z) = 1 := by simpa [G, he, v, j, p] using h.X_flux (hin hz')
    apply mem_interior_iff_mem_nhds.mpr
    have h₁ : ∀ᶠ q in 𝓝 (j z), p q ∈ thickening r S :=
      hp.preimage_mem_nhds (by rw [he]; exact isOpen_thickening.mem_nhds hz')
    have h₂ : ∀ᶠ q in 𝓝 (j z), G q ∈ Ioo (1/2 : ℝ) 2 :=
      hg.preimage_mem_nhds (by rw [h1]; exact isOpen_Ioo.mem_nhds (by constructor <;> norm_num))
    exact h₁.and h₂
  have hj : Continuous j := continuous_id.prodMk continuous_const
  obtain ⟨δ, hδ, hδW⟩ := (hS.image hj).exists_cthickening_subset_open isOpen_interior hW
  refine ⟨δ, hδ, fun x hx w hw t ht => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp hx
  have hdist : dist (x, t, w) (j z) ≤ δ := by
    simp only [j, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, max_le_iff]
    exact ⟨hxz.le, ht, hw⟩
  have hm : (x, t, w) ∈ W := interior_subset
    (hδW (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem j hz) hdist))
  refine ⟨thickening_subset_cthickening r S hm.1, G (x,t,w), hm.2, ?_⟩
  have hline : HasDerivAt (fun s : ℝ => x + s • (f.X x + w)) (f.X x + w) t := by
    simpa using ((hasDerivAt_id' t).smul_const (f.X x + w)).const_add x
  exact (h.diff h.smooth (hin hm.1)).hasFDerivAt.comp_hasDerivAt t hline

private theorem travel {x v : E3} {ψ : E3 → ℝ} {δ : ℝ} {C : Set E3}
    (h : ∀ t : ℝ, |t| ≤ δ → x + t • v ∈ C ∧
      ∃ d ∈ Ioo (1 / 2 : ℝ) 2, HasDerivAt (fun s : ℝ => ψ (x + s • v)) d t)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ δ) :
    (ψ x + t / 2 ≤ ψ (x + t • v) ∧ ψ (x + t • v) ≤ ψ x + 2*t) ∧
    (ψ x - 2*t ≤ ψ (x + (-t) • v) ∧ ψ (x + (-t) • v) ≤ ψ x - t / 2) := by
  have hp := slope_bounds (g := fun s => ψ (x + s • v)) ht fun s hs =>
    (h s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans ht')).2
  have hn := slope_bounds (g := fun s => ψ (x + s • v)) (neg_nonpos.mpr ht) fun s hs =>
    (h s (by rw [abs_of_nonpos hs.2]; linarith [hs.1])).2
  simp only [zero_smul, add_zero, sub_zero, zero_sub, neg_neg] at hp hn
  constructor <;> constructor <;> linarith

private theorem reach_center {x v : E3} {ψ : E3 → ℝ} {c δ ε M : ℝ} {C : Set E3}
    (h : ∀ t : ℝ, |t| ≤ δ → x + t • v ∈ C ∧
      ∃ d ∈ Ioo (1 / 2 : ℝ) 2, HasDerivAt (fun s : ℝ => ψ (x + s • v)) d t)
    (hx : |ψ x - c| ≤ ε) (hv : ‖v‖ ≤ M) (hε : 0 < ε) (hεδ : 2*ε ≤ δ) :
    ∃ z ∈ C, ψ z = c ∧ ‖x - z‖ ≤ 2*M*ε ∧ segment ℝ z x ⊆ C := by
  have he := travel h (show 0 ≤ 2*ε by positivity) hεδ
  have hc : ContinuousOn (fun t : ℝ => ψ (x + t • v)) (Icc (-(2*ε)) (2*ε)) := by
    intro t ht
    obtain ⟨d, -, hd⟩ := (h t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (by linarith) hc
    (show c ∈ Icc _ _ from ⟨by linarith [(abs_le.mp hx).2, he.2.2],
      by linarith [(abs_le.mp hx).1, he.1.1]⟩)
  have htd := (abs_le.mpr ht).trans hεδ
  refine ⟨_, (h t htd).1, ht', ?_, ?_⟩
  · rw [← norm_neg, neg_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖v‖ ≤ 2*ε*M := mul_le_mul (abs_le.mpr ht) hv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [segment_symm]
    refine segment_param fun θ hθ => (h _ ?_).1
    rw [abs_mul, abs_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans htd

private theorem longer_side {x v : E3} {ψ : E3 → ℝ} {δ ε a b : ℝ} {C : Set E3}
    (h : ∀ w : E3, ‖w‖ ≤ δ → ∀ t : ℝ, |t| ≤ δ → x + t • (v + w) ∈ C ∧
      ∃ d ∈ Ioo (1 / 2 : ℝ) 2, HasDerivAt (fun s : ℝ => ψ (x + s • (v + w))) d t)
    (hx : ψ x ∈ Icc a b) (hε : b - a = ε) (hεδ : 2*ε ≤ δ) :
    ∃ v' : E3, ‖v'‖ = ‖v‖ ∧ ∀ w : E3, ‖w‖ ≤ δ → ∀ t ∈ Icc 0 (ε / 4),
      segment ℝ x (x + t • (v' + w)) ⊆ {y | y ∈ C ∧ ψ y ∈ Icc a b} := by
  have hstep : ∀ t ∈ Icc 0 (ε / 4), ∀ θ ∈ Icc (0 : ℝ) 1,
      0 ≤ θ*t ∧ θ*t ≤ ε / 4 ∧ θ*t ≤ δ := by
    intro t ht θ hθ
    have h1 := (mul_le_of_le_one_left ht.1 hθ.2).trans ht.2
    exact ⟨mul_nonneg hθ.1 ht.1, h1, by linarith [ht.1, ht.2]⟩
  rcases le_total (ψ x) ((a+b)/2) with hy | hy
  · refine ⟨v, rfl, fun w hw t ht => segment_param fun θ hθ => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hstep t ht θ hθ
    have hp := (travel (h w hw) h₁ h₃).1
    exact ⟨(h w hw _ (by rw [abs_of_nonneg h₁]; exact h₃)).1,
      by linarith [hx.1, hp.1], by linarith [hp.2]⟩
  · refine ⟨-v, norm_neg _, fun w hw t ht => segment_param fun θ hθ => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hstep t ht θ hθ
    have hw' : ‖-w‖ ≤ δ := by rwa [norm_neg]
    have hn := (travel (h _ hw') h₁ h₃).2
    rw [show (θ*t) • (-v + w) = (-(θ*t)) • (v + -w) by module]
    exact ⟨(h _ hw' _ (by rw [abs_neg, abs_of_nonneg h₁]; exact h₃)).1,
      by linarith [hn.1], by linarith [hx.2, hn.2]⟩

/-- A single regular collar gives the higher derivative geometry on both sides.
The two possible intervals in flux are [c,c+ε] and [c-ε,c]. -/
theorem Regular.slabs {f : Meridian} {U S : Set E3} {c r : ℝ} {D : ℝ → Set E3}
    (h : f.Regular U) (hS : IsCompact S) (hr : 0 < r) (hu : cthickening r S ⊆ U)
    (hl : ∀ x ∈ U, f.ψ x = c → x ∈ S)
    (hD : ∀ ε, ∃ a b : ℝ, b - a = ε ∧ (a = c ∨ b = c) ∧
      D ε = {x | x ∈ cthickening r S ∧ f.ψ x ∈ Icc a b})
    (hnear : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), D ε ⊆ thickening δ S) :
    Slabs S (cthickening r S) U D := by
  obtain ⟨δ, hδ, hline⟩ := h.straight_segments hS hr hu
  obtain ⟨M, hM⟩ := hS.cthickening.exists_bound_of_continuousOn (h.smooth_X.continuousOn.mono hu)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 2*ε ≤ δ ∧ D ε ⊆ thickening δ S := by
    filter_upwards [self_mem_nhdsWithin, hnear δ hδ,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < δ/2 by positivity))]
      with ε hε he (he' : ε < δ/2)
    exact ⟨hε, by linarith, he⟩
  have hs : ∀ ε, D ε ⊆ cthickening r S := by
    intro ε
    obtain ⟨a, b, -, -, he⟩ := hD ε
    rw [he]
    exact fun _ hx => hx.1
  refine ⟨h.isOpen, hS.cthickening, hu, hs, ⟨2 * max M 1, by positivity, ?_⟩,
    ⟨max M 1, by positivity, δ, hδ, ?_⟩⟩
  · filter_upwards [hev] with ε hε
    intro x hx
    have hl' := hline x (hε.2.2 hx) 0 (by rw [norm_zero]; exact hδ.le)
    simp only [add_zero] at hl'
    have hxc : |f.ψ x - c| ≤ ε := by
      obtain ⟨a, b, hab, hcb, hset⟩ := hD ε
      rw [hset] at hx
      rcases hcb with rfl | rfl <;> rw [abs_le] <;> constructor <;>
        linarith [hx.2.1, hx.2.2, hε.1]
    obtain ⟨z, hz, hz', hdist, hseg⟩ := reach_center hl' hxc
      ((hM x (hs ε hx)).trans (le_max_left M 1)) hε.1 hε.2.1
    exact ⟨z, hl z (hu hz) hz', hdist, hseg⟩
  · filter_upwards [hev] with ε hε
    intro x hx
    have hu' := hε.2.2 hx
    have hxM := hM x (hs ε hx)
    obtain ⟨a, b, hab, -, hset⟩ := hD ε
    rw [hset] at hx ⊢
    obtain ⟨v, hv, hv'⟩ := longer_side (hline x hu') hx.2 hab hε.2.1
    exact ⟨v, hv.le.trans (hxM.trans (le_max_left _ _)), hv'⟩

end QS.Meridian

namespace QS.JoinSetting

open Set Metric Filter Topology

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}

/-- Geometry of the meridian slabs, with the radius and sign quantifiers of the two mode lemmas. -/
theorem meridian_slabs (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
    {c : ℝ} (hc : ∀ x ∈ leaf V s t₀, Ψ x = c) :
    ∃ (α : ℝ → ℝ) (U : Set E3), α c = A t₀ ∧ (Meridian.reference o e Ψ α).Adapted U V Ψ s A ∧
      ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
        Meridian.Slabs (leaf V s t₀) (cthickening r (leaf V s t₀)) U
          (joinSlab (leaf V s t₀) o e Ψ c r τ) := by
  set S := leaf V s t₀
  obtain ⟨α, d, hd, hα, ha, hl⟩ := h.meridian_collar hc
  obtain ⟨r₁, hr₁, -, hs⟩ := h.joinSlab_subset hc
  refine ⟨α, thickening d S, hα, ha, min (d/2) r₁, by positivity, fun r hr τ hτ => ?_⟩
  have hin := cthickening_subset_thickening' hd
    (show r < d by linarith [hr.2.trans (min_le_left _ _)]) S
  apply ha.regular.slabs (h.band.label.compact t₀ h.mem) hr.1 hin
    (c := c) (fun x hx => (hl x hx).mp)
  · intro ε
    rcases hτ with rfl | rfl
    · refine ⟨c, c+ε, by ring, Or.inl rfl, ?_⟩
      ext x
      simp only [S, joinSlab, Meridian.reference, mem_ofPred_eq, mem_Icc, one_mul,
        sub_nonneg, sub_le_iff_le_add, add_comm ε c]
    · refine ⟨c-ε, c, by ring, Or.inr rfl, ?_⟩
      ext x
      simp only [S, joinSlab, Meridian.reference, mem_ofPred_eq, mem_Icc, neg_one_mul, neg_sub,
        sub_nonneg]
      exact and_congr_right fun _ => by constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  · intro δ hδ
    obtain ⟨ε₁, he, hsub⟩ := hs r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩ τ hτ
      _ isOpen_thickening (self_subset_thickening hδ S)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)]
      with ε hε (he' : ε < ε₁)
    exact hsub ε ⟨hε, he'.le⟩

end QS.JoinSetting
