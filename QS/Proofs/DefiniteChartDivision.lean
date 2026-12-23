module

public import QS.Proofs.DefiniteChartProfile
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth division of a radial covector in Cartesian coordinates, with the
longitude retained as a smooth parameter. -/

public section

namespace QS.DefiniteDisk.Chart

open Set Filter BoozerDisk
open scoped ContDiff Topology

variable {δ : ℝ} {a b : ℝ × ℝ × ℝ → ℝ}

/-- Test equality along a line through the exceptional point. -/
theorem eq_along {x : ℝ × ℝ × ℝ} (hx : x ∈ tube δ)
    (ha : ContinuousOn a (tube δ)) (hb : ContinuousOn b (tube δ))
    (p : ℝ → ℝ × ℝ × ℝ) (hp : Continuous p) (he : p 0 = x)
    (h : ∀ t, t ≠ 0 → p t ∈ tube δ → a (p t) = b (p t)) : a x = b x := by
  have hl : Tendsto p (𝓝[≠] 0) (𝓝 x) :=
    (he ▸ hp.tendsto 0 : Tendsto p (𝓝 0) (𝓝 x)).mono_left nhdsWithin_le_nhds
  have hm := (open_tube _).mem_nhds hx
  have heq : (a ∘ p) =ᶠ[𝓝[≠] 0] (b ∘ p) := by
    filter_upwards [self_mem_nhdsWithin, hl.eventually_mem hm] with t ht hpt
    exact h t ht hpt
  exact tendsto_nhds_unique (((ha.continuousAt hm).tendsto.comp hl).congr' heq)
    ((hb.continuousAt hm).tendsto.comp hl)

private theorem shrink_u {y : ℝ × ℝ × ℝ} (hy : y ∈ tube δ) {t : ℝ} (ht : t ∈ uIcc 0 1) :
    (y.1,t*y.2.1,y.2.2) ∈ tube δ := by
  rw [uIcc_of_le zero_le_one] at ht
  refine ⟨trivial, ?_⟩
  have h := hy.2
  change (y.2.1 ^ 2 + y.2.2 ^ 2) / 2 < δ at h
  change ((t * y.2.1) ^ 2 + y.2.2 ^ 2) / 2 < δ
  rw [mul_pow]
  have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  linarith [mul_le_of_le_one_left (sq_nonneg y.2.1) hsq]

private theorem divide_u (ha : ContDiffOn ℝ ∞ a (tube δ))
    (h0 : ∀ y ∈ tube δ, a (y.1, 0, y.2.2) = 0) :
    ∃ β : ℝ × ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ β (tube δ) ∧
      ∀ y ∈ tube δ, a y = y.2.1 * β y := by
  let p := fun (y : ℝ × ℝ × ℝ) (t : ℝ) => (y.1, t * y.2.1, y.2.2)
  let k := fun y t => fderiv ℝ a (p y t) (0,1,0)
  have hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (tube δ ×ˢ uIcc 0 1) := by
    have hs : ContDiffOn ℝ ∞ (Function.uncurry p) (tube δ ×ˢ uIcc 0 1) := by
      unfold Function.uncurry p
      fun_prop
    exact ((ha.fderiv_of_isOpen (open_tube _) (m := ∞) (by simp)).comp hs
      (fun _ h => shrink_u h.1 h.2)).clm_apply contDiffOn_const
  refine ⟨fun y => ∫ t in (0 : ℝ)..1, k y t, hk.parametric_intervalIntegral (open_tube _), ?_⟩
  intro y hy
  have hc : ContinuousOn (k y) (uIcc 0 1) :=
    hk.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hy, ht⟩)
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u => a (p y u)) (y.2.1 * k y t) t := by
    intro t ht
    have hp : HasDerivAt (p y) (y.2.1 • ((0,1,0) : ℝ × ℝ × ℝ)) t := by
      have h := (hasDerivAt_const t y.1).prodMk
        (((hasDerivAt_id' t).mul_const y.2.1).prodMk (hasDerivAt_const t y.2.2))
      simpa [p] using! h
    have had := (ha.contDiffAt ((open_tube _).mem_nhds (shrink_u hy ht))).differentiableAt
      (by simp)
    simpa only [map_smul, smul_eq_mul, k, p] using! had.hasFDerivAt.comp_hasDerivAt t hp
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuousOn_const.mul hc).intervalIntegrable]
  simp [p, h0 y hy]

theorem divide_radial (ha : ContDiffOn ℝ ∞ a (tube δ)) (hb : ContDiffOn ℝ ∞ b (tube δ))
    (hr : ∀ y ∈ tube δ, y.2.1 * b y = y.2.2 * a y) :
    ∃ β : ℝ × ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ β (tube δ) ∧
      ∀ y ∈ tube δ, a y = y.2.1 * β y ∧ b y = y.2.2 * β y := by
  have h0 : ∀ y ∈ tube δ, a (y.1, 0, y.2.2) = 0 := by
    intro y hy
    have hm : (y.1,(0 : ℝ),y.2.2) ∈ tube δ := by
      simpa using (shrink_u hy left_mem_uIcc)
    have hvan : ∀ t : ℝ, t ≠ 0 → (y.1,(0 : ℝ),t) ∈ tube δ → a (y.1,0,t) = 0 := by
      intro t ht h
      have he := hr _ h
      dsimp only at he
      rw [zero_mul] at he
      exact (mul_eq_zero.mp he.symm).resolve_left ht
    rcases eq_or_ne y.2.2 0 with h | h
    · exact eq_along hm ha.continuousOn (b := fun _ => 0) continuousOn_const
        (fun t => (y.1,0,t)) (by fun_prop) (by simp [h]) hvan
    · exact hvan _ h hm
  obtain ⟨β,hs,he⟩ := divide_u ha h0
  refine ⟨β, hs, fun y hy => ⟨he y hy, ?_⟩⟩
  have hv : ∀ w ∈ tube δ, w.2.1 ≠ 0 → b w = w.2.2 * β w := by
    intro w hw hn
    apply mul_left_cancel₀ hn
    rw [hr _ hw, he _ hw]
    ring
  rcases eq_or_ne y.2.1 0 with h | h
  · exact eq_along hy hb.continuousOn (b := fun w => w.2.2 * β w)
      (continuousOn_snd.snd.mul hs.continuousOn) (fun t => (y.1,t,y.2.2)) (by fun_prop)
      (by simp [← h]) (fun t ht hw => hv _ hw ht)
  · exact hv y hy h

end QS.DefiniteDisk.Chart
