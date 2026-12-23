module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import QS.Proofs.IsodynamicJoinGeometryCubic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The meridian in one variable.

The meridian curve of the join satisfies `x' = 2q`, `q' = c'(x)`, `z' = -U(x)` with `q² = c(x)`,
`U = K - P x / 2`, `c(r) = r F₀ - A² - r U(r)²`, and stays in `a ≤ x ≤ b`, with bounded `z`.
* `planar_turn_after`: turns (`q = 0`) occur after every time.
* `planar_reflect`: at a turn the orbit is reflected (uniqueness for `(x, q)' = (2q, c'(x))`,
  Lipschitz on `[a, b] × ℝ`).
* `planar_next_turn`, `planar_arc`: turns are isolated; an arc from `x = a` to `x = b`.
* `planar_close`: `x` is periodic and bounded `z` forces equal heights at the turns (no improper
  integral `∫ U/√c`).
* `planar_graph`, `planar_two_graphs`: the range of `(x, z)` is two graphs `z_c ± h`. -/

public section

namespace QS.IsodynamicJoin

open Set

/-- `c'` is Lipschitz on `[a, b]` for `0 < a`: `c'(r) - c'(r') = (r - r')(2KP - (3/4)P²(r + r'))`. -/
theorem cubic_deriv_sub (F₀ A K P r r' : ℝ) :
    deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) r -
      deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) r' =
      (r - r') * (2 * K * P - 3 / 4 * P ^ 2 * (r + r')) := by
  rw [deriv_cubic, deriv_cubic]; ring

/-- The reflection at a turn. -/
theorem planar_reflect {F₀ A K P a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {xf qf zf : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt xf (2 * qf t) t)
    (hq : ∀ t, HasDerivAt qf
      (deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) (xf t)) t)
    (hz : ∀ t, HasDerivAt zf (-(K - P * xf t / 2)) t)
    (hxab : ∀ t, a ≤ xf t ∧ xf t ≤ b) {t₁ : ℝ} (h0 : qf t₁ = 0) (s : ℝ) :
    xf (t₁ + s) = xf (t₁ - s) ∧ qf (t₁ + s) = -qf (t₁ - s) ∧
      zf (t₁ + s) + zf (t₁ - s) = 2 * zf t₁ := by
  set c' := deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) with hc'
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p => (2 * p.2, c' p.1)
  let S : ℝ → Set (ℝ × ℝ) := fun _ => {p | a ≤ p.1 ∧ p.1 ≤ b}
  set L : ℝ := 2 + 2 * |K * P| + 3 / 2 * P ^ 2 * b with hL
  have hPb : 0 ≤ P ^ 2 * b := mul_nonneg (sq_nonneg P) (by linarith)
  have hKP := abs_nonneg (K * P)
  have hL2 : 2 ≤ L := by rw [hL]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hlip : ∀ t, LipschitzOnWith (Real.toNNReal L) (v t) (S t) := by
    intro t
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp p' hp'
    rw [Real.coe_toNNReal _ hL0, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
      Real.dist_eq, Real.dist_eq]
    have hm1 : |p.1 - p'.1| ≤ max |p.1 - p'.1| |p.2 - p'.2| := le_max_left _ _
    have hm2 : |p.2 - p'.2| ≤ max |p.1 - p'.1| |p.2 - p'.2| := le_max_right _ _
    have hn : 0 ≤ |p.1 - p'.1| := abs_nonneg _
    apply max_le
    · show |2 * p.2 - 2 * p'.2| ≤ _
      rw [show 2 * p.2 - 2 * p'.2 = 2 * (p.2 - p'.2) by ring, abs_mul, abs_two]
      nlinarith [abs_nonneg (p.2 - p'.2)]
    · show |c' p.1 - c' p'.1| ≤ _
      rw [hc', cubic_deriv_sub, abs_mul]
      have hb1 : |2 * K * P - 3 / 4 * P ^ 2 * (p.1 + p'.1)| ≤ L := by
        have h1 : |2 * K * P - 3 / 4 * P ^ 2 * (p.1 + p'.1)| ≤
            |2 * K * P| + |3 / 4 * P ^ 2 * (p.1 + p'.1)| := abs_sub _ _
        have h2 : |2 * K * P| = 2 * |K * P| := by rw [mul_assoc, abs_mul, abs_two]
        have h3 : |3 / 4 * P ^ 2 * (p.1 + p'.1)| = 3 / 4 * P ^ 2 * (p.1 + p'.1) := by
          apply abs_of_nonneg
          have := hp.1; have := hp'.1
          have : 0 ≤ p.1 + p'.1 := by linarith
          positivity
        have h4 : 3 / 4 * P ^ 2 * (p.1 + p'.1) ≤ 3 / 2 * P ^ 2 * b := by
          have := hp.2; have := hp'.2
          nlinarith [sq_nonneg P]
        rw [hL]; linarith
      calc |p.1 - p'.1| * |2 * K * P - 3 / 4 * P ^ 2 * (p.1 + p'.1)|
          ≤ |p.1 - p'.1| * L := mul_le_mul_of_nonneg_left hb1 hn
        _ ≤ max |p.1 - p'.1| |p.2 - p'.2| * L := mul_le_mul_of_nonneg_right hm1 hL0
        _ = L * max |p.1 - p'.1| |p.2 - p'.2| := mul_comm _ _
  let f : ℝ → ℝ × ℝ := fun s => (xf (t₁ + s), qf (t₁ + s))
  let g : ℝ → ℝ × ℝ := fun s => (xf (t₁ - s), -qf (t₁ - s))
  have hf : ∀ s, HasDerivAt f (v s (f s)) s ∧ f s ∈ S s := by
    intro s
    refine ⟨?_, hxab _⟩
    exact ((hx (t₁ + s)).comp_const_add t₁ s).prodMk ((hq (t₁ + s)).comp_const_add t₁ s)
  have hg : ∀ s, HasDerivAt g (v s (g s)) s ∧ g s ∈ S s := by
    intro s
    refine ⟨?_, hxab _⟩
    have h1 := (hx (t₁ - s)).comp_const_sub t₁ s
    have h2 := ((hq (t₁ - s)).comp_const_sub t₁ s).neg
    have h3 := h1.prodMk h2
    convert h3 using 1
    show (2 * -qf (t₁ - s), c' (xf (t₁ - s))) = (-(2 * qf (t₁ - s)), -(-c' (xf (t₁ - s))))
    rw [neg_neg, mul_neg]
  have heq : f 0 = g 0 := by
    show (xf (t₁ + 0), qf (t₁ + 0)) = (xf (t₁ - 0), -qf (t₁ - 0))
    rw [add_zero, sub_zero, h0, neg_zero]
  have hfg := ODE_solution_unique_univ hlip hf hg heq
  have hfg' := congrFun hfg s
  have e1 : xf (t₁ + s) = xf (t₁ - s) := congrArg Prod.fst hfg'
  have e2 : qf (t₁ + s) = -qf (t₁ - s) := congrArg Prod.snd hfg'
  refine ⟨e1, e2, ?_⟩
  -- the height
  have hzs : ∀ σ, HasDerivAt (fun σ => zf (t₁ + σ) + zf (t₁ - σ)) 0 σ := by
    intro σ
    have h1 := (hz (t₁ + σ)).comp_const_add t₁ σ
    have h2 := (hz (t₁ - σ)).comp_const_sub t₁ σ
    have h3 := h1.add h2
    have hxσ : xf (t₁ + σ) = xf (t₁ - σ) := congrArg Prod.fst (congrFun hfg σ)
    convert h3 using 1
    rw [hxσ]; ring
  have := is_const_of_deriv_eq_zero (fun σ => (hzs σ).differentiableAt) (fun σ => (hzs σ).deriv) s 0
  simp only [add_zero, sub_zero] at this
  linarith

/-- Two-sided mean value bounds. -/
theorem le_of_deriv_ge {φ φ' : ℝ → ℝ} {k s t : ℝ} (hst : s ≤ t) (hφ : ∀ u, HasDerivAt φ (φ' u) u)
    (hk : ∀ u, s ≤ u → u ≤ t → k ≤ φ' u) : φ s + k * (t - s) ≤ φ t := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  have hc : ContinuousOn φ (Icc s t) := fun u _ => (hφ u).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hc (fun u _ => hφ u)
  have h1 := hk ξ hξ.1.le hξ.2.le
  rw [hslope, le_div_iff₀ (by linarith)] at h1
  linarith

theorem le_of_deriv_le {φ φ' : ℝ → ℝ} {k s t : ℝ} (hst : s ≤ t) (hφ : ∀ u, HasDerivAt φ (φ' u) u)
    (hk : ∀ u, s ≤ u → u ≤ t → φ' u ≤ k) : φ t ≤ φ s + k * (t - s) := by
  have := le_of_deriv_ge (φ := fun u => -φ u) (φ' := fun u => -φ' u) (k := -k) hst
    (fun u => (hφ u).neg) (fun u h1 h2 => by have := hk u h1 h2; linarith)
  linarith

/-- No orbit keeps `g > 0` forever: either `f` comes close to `β`, where `g' = h(f) < h(β)/2 < 0`
drives `g` negative, or `f` stays in a compact part of `(α, β)`, where `g ≥ √m > 0` drives `f`
past `β`. -/
theorem turn_generic {f g h C : ℝ → ℝ} {α β : ℝ} (hαβ : α < β) (hh : Continuous h)
    (hC : Continuous C) (hCpos : ∀ r, α < r → r < β → 0 < C r) (hCα : C α ≤ 0) (hhb : h β < 0)
    (hf : ∀ t, HasDerivAt f (2 * g t) t) (hg : ∀ t, HasDerivAt g (h (f t)) t)
    (hE : ∀ t, g t ^ 2 = C (f t)) (hfab : ∀ t, α ≤ f t ∧ f t ≤ β) {t₀ : ℝ}
    (hpos : ∀ t, t₀ ≤ t → 0 < g t) : False := by
  have hmono : ∀ s t, t₀ ≤ s → s ≤ t → f s ≤ f t := by
    intro s t hs hst
    have := le_of_deriv_ge (φ' := fun u => 2 * g u) (k := 0) hst hf
      (fun u hu _ => by have := hpos u (by linarith); linarith)
    linarith
  have hev : ∀ᶠ r in nhds β, h r < h β / 2 :=
    hh.continuousAt.eventually_lt continuousAt_const (by linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  by_cases hA : ∃ t₁, t₀ ≤ t₁ ∧ β - δ < f t₁
  · obtain ⟨t₁, ht₁, hft₁⟩ := hA
    have hg' : ∀ u, t₁ ≤ u → h (f u) ≤ h β / 2 := by
      intro u hu
      have h1 := hmono t₁ u ht₁ hu
      have h2 := (hfab u).2
      have : dist (f u) β < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      exact (hball this).le
    have hT : t₁ ≤ t₁ + (2 * g t₁ / (-h β) + 1) := by
      have := hpos t₁ ht₁
      have : 0 ≤ 2 * g t₁ / (-h β) := div_nonneg (by linarith) (by linarith)
      linarith
    have key := le_of_deriv_le (φ' := fun u => h (f u)) (k := h β / 2) hT hg
      (fun u hu _ => hg' u hu)
    have e : h β / 2 * (t₁ + (2 * g t₁ / (-h β) + 1) - t₁) = -g t₁ + h β / 2 := by
      have : h β ≠ 0 := hhb.ne
      field_simp
      ring
    rw [e] at key
    have := hpos _ (by linarith : t₀ ≤ t₁ + (2 * g t₁ / (-h β) + 1))
    linarith
  · push_neg at hA
    have hα₀ : α < f t₀ := by
      rcases eq_or_lt_of_le (hfab t₀).1 with he | hlt
      · have := hE t₀
        rw [← he] at this
        have := hpos t₀ le_rfl
        nlinarith
      · exact hlt
    have hβ₀ := hA t₀ le_rfl
    obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hβ₀) hC.continuousOn
    have hm : 0 < C r₀ := hCpos r₀ (by linarith [hr₀.1]) (by linarith [hr₀.2])
    have hgm : ∀ t, t₀ ≤ t → Real.sqrt (C r₀) ≤ g t := by
      intro t ht
      have h1 : C r₀ ≤ g t ^ 2 := by
        rw [hE t]; exact hmin ⟨hmono t₀ t le_rfl ht, hA t ht⟩
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (hpos t ht).le] at h2
    have hsm : 0 < Real.sqrt (C r₀) := Real.sqrt_pos.2 hm
    set T := t₀ + ((β - α) / (2 * Real.sqrt (C r₀)) + 1) with hTdef
    have hT : t₀ ≤ T := by
      have : 0 ≤ (β - α) / (2 * Real.sqrt (C r₀)) := div_nonneg (by linarith) (by positivity)
      linarith
    have key := le_of_deriv_ge (φ' := fun u => 2 * g u) (k := 2 * Real.sqrt (C r₀)) hT hf
      (fun u hu _ => by have := hgm u hu; linarith)
    have e : 2 * Real.sqrt (C r₀) * (T - t₀) = (β - α) + 2 * Real.sqrt (C r₀) := by
      rw [hTdef]; field_simp; ring
    rw [e] at key
    have := (hfab T).2
    linarith

/-- Turns exist after every time. -/
theorem planar_turn_after {c c' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hcc : Continuous c)
    (hcc' : Continuous c') (hca : c a = 0) (hcb : c b = 0)
    (hpos : ∀ r, a < r → r < b → 0 < c r) (hda : 0 < c' a) (hdb : c' b < 0)
    {xf qf : ℝ → ℝ} (hx : ∀ t, HasDerivAt xf (2 * qf t) t) (hq : ∀ t, HasDerivAt qf (c' (xf t)) t)
    (hE : ∀ t, qf t ^ 2 = c (xf t)) (hxab : ∀ t, a ≤ xf t ∧ xf t ≤ b) (t₀ : ℝ) :
    ∃ t, t₀ ≤ t ∧ qf t = 0 := by
  by_contra hne
  push_neg at hne
  have hqc : Continuous qf := continuous_iff_continuousAt.2 fun t => (hq t).continuousAt
  rcases lt_or_gt_of_ne (hne t₀ le_rfl) with hneg | hpos0
  · have hall : ∀ t, t₀ ≤ t → 0 < -qf t := by
      intro t ht
      by_contra hc
      push_neg at hc
      have hc' : 0 < qf t := lt_of_le_of_ne (by linarith) (hne t ht).symm
      obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc ht hqc.continuousOn ⟨hneg.le, hc'.le⟩
      exact hne ξ hξ.1 hξ0
    exact turn_generic (f := fun t => -xf t) (g := fun t => -qf t) (h := fun r => -c' (-r))
      (C := fun r => c (-r)) (α := -b) (β := -a) (by linarith) (by fun_prop) (by fun_prop)
      (fun r h1 h2 => hpos (-r) (by linarith) (by linarith)) (by simp [hcb])
      (by simp only [neg_neg]; linarith)
      (fun t => by convert (hx t).neg using 1; ring)
      (fun t => by convert (hq t).neg using 1; simp)
      (fun t => by simp only [neg_neg, neg_sq]; exact hE t)
      (fun t => ⟨by linarith [(hxab t).2], by linarith [(hxab t).1]⟩) hall
  · have hall : ∀ t, t₀ ≤ t → 0 < qf t := by
      intro t ht
      by_contra hc
      push_neg at hc
      have hc' : qf t < 0 := lt_of_le_of_ne hc (hne t ht)
      obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' ht hqc.continuousOn ⟨hc'.le, hpos0.le⟩
      exact hne ξ hξ.1 hξ0
    exact turn_generic (h := c') (C := c) hab hcc' hcc hpos hca.le hdb hx hq hE hxab hall

/-- The next turn: turns are isolated (`q' = c'(x) ≠ 0` at a turn), and the turns after
`t₁ + ε` form a closed nonempty set. -/
theorem planar_next_turn {c c' : ℝ → ℝ} {a b : ℝ}
    (hroot : ∀ r, a ≤ r → r ≤ b → (c r = 0 ↔ r = a ∨ r = b)) (hda : c' a ≠ 0) (hdb : c' b ≠ 0)
    {xf qf : ℝ → ℝ} (hq : ∀ t, HasDerivAt qf (c' (xf t)) t)
    (hE : ∀ t, qf t ^ 2 = c (xf t)) (hxab : ∀ t, a ≤ xf t ∧ xf t ≤ b)
    (hturn : ∀ t₀, ∃ t, t₀ ≤ t ∧ qf t = 0) {t₁ : ℝ} (h0 : qf t₁ = 0) :
    ∃ t₂, t₁ < t₂ ∧ qf t₂ = 0 ∧ ∀ t, t₁ < t → t < t₂ → qf t ≠ 0 := by
  have hx1 : xf t₁ = a ∨ xf t₁ = b :=
    (hroot _ (hxab t₁).1 (hxab t₁).2).1 (by rw [← hE t₁, h0]; ring)
  have hne : c' (xf t₁) ≠ 0 := by rcases hx1 with h | h <;> rw [h] <;> assumption
  have hev := eventually_nhdsWithin_iff.1 ((hq t₁).eventually_ne (c := 0) hne)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hiso : ∀ t, t₁ < t → t < t₁ + ε → qf t ≠ 0 := by
    intro t h1 h2
    have hd : dist t t₁ < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have := hball hd (show t ∈ ({t₁}ᶜ : Set ℝ) from fun h => by
      rw [Set.mem_singleton_iff] at h; linarith)
    exact this
  have hqc : Continuous qf := continuous_iff_continuousAt.2 fun t => (hq t).continuousAt
  have hSc : IsClosed {t | t₁ + ε ≤ t ∧ qf t = 0} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_eq hqc continuous_const)
  obtain ⟨t', ht', hq'⟩ := hturn (t₁ + ε)
  have hSne : ({t | t₁ + ε ≤ t ∧ qf t = 0} : Set ℝ).Nonempty := ⟨t', ht', hq'⟩
  have hSb : BddBelow {t | t₁ + ε ≤ t ∧ qf t = 0} := ⟨t₁ + ε, fun t ht => ht.1⟩
  have hmem := hSc.csInf_mem hSne hSb
  refine ⟨sInf {t | t₁ + ε ≤ t ∧ qf t = 0}, by linarith [hmem.1], hmem.2, ?_⟩
  intro t h1 h2 hqt
  by_cases ht : t < t₁ + ε
  · exact hiso t h1 ht hqt
  · push_neg at ht
    have := csInf_le hSb ⟨ht, hqt⟩
    linarith

/-- An arc from a turn at `a` to the next turn at `b` with `q > 0` between. -/
theorem planar_arc {c c' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hroot : ∀ r, a ≤ r → r ≤ b → (c r = 0 ↔ r = a ∨ r = b)) (hda : c' a ≠ 0) (hdb : c' b ≠ 0)
    {xf qf : ℝ → ℝ} (hx : ∀ t, HasDerivAt xf (2 * qf t) t) (hq : ∀ t, HasDerivAt qf (c' (xf t)) t)
    (hE : ∀ t, qf t ^ 2 = c (xf t)) (hxab : ∀ t, a ≤ xf t ∧ xf t ≤ b)
    (hturn : ∀ t₀, ∃ t, t₀ ≤ t ∧ qf t = 0)
    (hrefl : ∀ t₁, qf t₁ = 0 → ∀ s, xf (t₁ + s) = xf (t₁ - s) ∧ qf (t₁ + s) = -qf (t₁ - s)) :
    ∃ t₁ t₂, t₁ < t₂ ∧ qf t₁ = 0 ∧ qf t₂ = 0 ∧ xf t₁ = a ∧ xf t₂ = b ∧
      ∀ t, t₁ < t → t < t₂ → 0 < qf t := by
  obtain ⟨t₀, -, h0⟩ := hturn 0
  obtain ⟨t₂, h02, h2, hne⟩ := planar_next_turn hroot hda hdb hq hE hxab hturn h0
  have hqc : Continuous qf := continuous_iff_continuousAt.2 fun t => (hq t).continuousAt
  have hxroot : ∀ t, qf t = 0 → xf t = a ∨ xf t = b := fun t h =>
    (hroot _ (hxab t).1 (hxab t).2).1 (by rw [← hE t, h]; ring)
  -- one sign on the open arc
  have hsgn : ∀ t s, t₀ < t → t < t₂ → t₀ < s → s < t₂ → 0 < qf t → 0 < qf s := by
    intro t s ht1 ht2 hs1 hs2 hpt
    by_contra hc
    push_neg at hc
    have hc' : qf s < 0 := lt_of_le_of_ne hc (hne s hs1 hs2)
    obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_uIcc (a := t) (b := s) hqc.continuousOn
      (show (0 : ℝ) ∈ Set.uIcc (qf t) (qf s) from Set.mem_uIcc.2 (Or.inr ⟨hc'.le, hpt.le⟩))
    have h1 : t₀ < ξ := by
      rcases Set.mem_uIcc.1 hξ with h | h <;> linarith [h.1]
    have h2' : ξ < t₂ := by
      rcases Set.mem_uIcc.1 hξ with h | h <;> linarith [h.2]
    exact hne ξ h1 h2' hξ0
  -- the slope of x on [t₀, t₂]
  have hxc : ContinuousOn xf (Set.Icc t₀ t₂) := fun u _ => (hx u).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope xf (fun t => 2 * qf t) h02 hxc
    (fun u _ => hx u)
  have hξne := hne ξ hξ.1 hξ.2
  have hT : 0 < t₂ - t₀ := by linarith
  rcases lt_or_gt_of_ne hξne with hneg | hpos
  · -- decreasing: x t₀ = b, x t₂ = a; take the reflected arc after t₂
    have hall : ∀ t, t₀ < t → t < t₂ → qf t < 0 := by
      intro t h1 h2'
      by_contra hc
      push_neg at hc
      have hc' : 0 < qf t := lt_of_le_of_ne hc (hne t h1 h2').symm
      have := hsgn t ξ h1 h2' hξ.1 hξ.2 hc'
      linarith
    have hdec : xf t₂ < xf t₀ := by
      have : (xf t₂ - xf t₀) / (t₂ - t₀) < 0 := by rw [← hslope]; linarith
      have := (div_neg_iff.1 this)
      rcases this with h | h
      · linarith [h.2]
      · linarith [h.1]
    have hx0 : xf t₀ = b := by
      rcases hxroot t₀ h0 with h | h
      · rcases hxroot t₂ h2 with h' | h' <;> linarith [(hxab t₂).1]
      · exact h
    have hx2 : xf t₂ = a := by
      rcases hxroot t₂ h2 with h' | h'
      · exact h'
      · linarith
    refine ⟨t₂, t₂ + (t₂ - t₀), by linarith, h2, ?_, hx2, ?_, ?_⟩
    · have := (hrefl t₂ h2 (t₂ - t₀)).2
      rw [show t₂ - (t₂ - t₀) = t₀ by ring, h0, neg_zero] at this
      exact this
    · have := (hrefl t₂ h2 (t₂ - t₀)).1
      rw [show t₂ - (t₂ - t₀) = t₀ by ring, hx0] at this
      exact this
    · intro t h1 h2'
      have := (hrefl t₂ h2 (t - t₂)).2
      rw [show t₂ + (t - t₂) = t by ring] at this
      rw [this]
      have := hall (t₂ - (t - t₂)) (by linarith) (by linarith)
      linarith
  · have hall : ∀ t, t₀ < t → t < t₂ → 0 < qf t := fun t h1 h2' =>
      hsgn ξ t hξ.1 hξ.2 h1 h2' (by linarith)
    have hinc : xf t₀ < xf t₂ := by
      have : 0 < (xf t₂ - xf t₀) / (t₂ - t₀) := by rw [← hslope]; linarith
      have := (div_pos_iff.1 this)
      rcases this with h | h
      · linarith [h.1]
      · linarith [h.2]
    have hx0 : xf t₀ = a := by
      rcases hxroot t₀ h0 with h | h
      · exact h
      · linarith [(hxab t₂).2]
    have hx2 : xf t₂ = b := by
      rcases hxroot t₂ h2 with h' | h'
      · linarith [(hxab t₀).1]
      · exact h'
    exact ⟨t₀, t₂, h02, h0, h2, hx0, hx2, hall⟩

/-- Closing: the reflections at two turns make `x` `2T`-periodic and shift `z` by
`2(z(t₂) - z(t₁))` per period; bounded height forces no shift. -/
theorem planar_close {xf qf zf : ℝ → ℝ}
    (hrefl : ∀ t₁, qf t₁ = 0 → ∀ s, xf (t₁ + s) = xf (t₁ - s) ∧ qf (t₁ + s) = -qf (t₁ - s) ∧
      zf (t₁ + s) + zf (t₁ - s) = 2 * zf t₁)
    (hzb : BddAbove (Set.range zf) ∧ BddBelow (Set.range zf)) {t₁ t₂ : ℝ} (h12 : t₁ < t₂)
    (h1 : qf t₁ = 0) (h2 : qf t₂ = 0) :
    zf t₂ = zf t₁ ∧ ∀ t, xf (t + 2 * (t₂ - t₁)) = xf t ∧ zf (t + 2 * (t₂ - t₁)) = zf t := by
  have hper : ∀ t, xf (t + 2 * (t₂ - t₁)) = xf t ∧
      zf (t + 2 * (t₂ - t₁)) = zf t + 2 * (zf t₂ - zf t₁) := by
    intro t
    obtain ⟨a1, -, a3⟩ := hrefl t₂ h2 (t - t₁ + (t₂ - t₁))
    obtain ⟨b1, -, b3⟩ := hrefl t₁ h1 (t - t₁)
    rw [show t₂ + (t - t₁ + (t₂ - t₁)) = t + 2 * (t₂ - t₁) by ring,
      show t₂ - (t - t₁ + (t₂ - t₁)) = t₁ - (t - t₁) by ring] at a1 a3
    rw [show t₁ + (t - t₁) = t by ring] at b1 b3
    exact ⟨a1.trans b1.symm, by linarith⟩
  have hn : ∀ n : ℕ, zf (t₁ + n * (2 * (t₂ - t₁))) = zf t₁ + n * (2 * (zf t₂ - zf t₁)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have := (hper (t₁ + k * (2 * (t₂ - t₁)))).2
      rw [show t₁ + k * (2 * (t₂ - t₁)) + 2 * (t₂ - t₁) = t₁ + ((k : ℝ) + 1) * (2 * (t₂ - t₁)) by
        ring, ih] at this
      push_cast
      linarith
  have hΔ : zf t₂ = zf t₁ := by
    by_contra hne
    obtain ⟨M, hM⟩ := hzb.1
    obtain ⟨m, hm⟩ := hzb.2
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hne) with hlt | hgt
    · obtain ⟨n, hn'⟩ := exists_nat_gt ((zf t₁ - m) / (-(2 * (zf t₂ - zf t₁))))
      have h3 := hm (Set.mem_range_self (t₁ + n * (2 * (t₂ - t₁))))
      rw [hn n] at h3
      rw [div_lt_iff₀ (by linarith)] at hn'
      nlinarith
    · obtain ⟨n, hn'⟩ := exists_nat_gt ((M - zf t₁) / (2 * (zf t₂ - zf t₁)))
      have h3 := hM (Set.mem_range_self (t₁ + n * (2 * (t₂ - t₁))))
      rw [hn n] at h3
      rw [div_lt_iff₀ (by linarith)] at hn'
      nlinarith
  exact ⟨hΔ, fun t => ⟨(hper t).1, by rw [(hper t).2, hΔ]; ring⟩⟩

/-- The two graphs. An arc `[t₁, t₂]` from `x = a` to `x = b` with `x' = 2q > 0` inside, equal
heights `z_c` at both ends, `(x, z)` periodic with period `2(t₂ - t₁)` and reflected at `t₂`:
the range of `(x, z)` is two graphs `z_c ± h` over `[a, b]`. `x` is strictly monotone on the
arc, with continuous inverse `φ` (a continuous bijection of compact intervals); `z - z_c` has
no zero inside (Rolle twice gives two times with `x = 2K/P`), so `h = |z∘φ - z_c|`; the range
is the arc on `[t₁, t₂]` and its mirror on `[t₂, t₂ + T]` (`Periodic.exists_mem_Ico`). -/
theorem planar_graph {K P a b : ℝ} (hP : P ≠ 0) (hab : a < b) {xf qf zf : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt xf (2 * qf t) t) (hz : ∀ t, HasDerivAt zf (-(K - P * xf t / 2)) t)
    {t₁ t₂ : ℝ} (h12 : t₁ < t₂) (hxa : xf t₁ = a) (hxb : xf t₂ = b)
    (hqpos : ∀ t, t₁ < t → t < t₂ → 0 < qf t) (hz12 : zf t₂ = zf t₁)
    (hper : ∀ t, xf (t + 2 * (t₂ - t₁)) = xf t ∧ zf (t + 2 * (t₂ - t₁)) = zf t)
    (hrefl₂ : ∀ s, xf (t₂ + s) = xf (t₂ - s) ∧ zf (t₂ + s) + zf (t₂ - s) = 2 * zf t₂) :
    ∃ (zc : ℝ) (hf : ℝ → ℝ), ContinuousOn hf (Set.Icc a b) ∧ hf a = 0 ∧ hf b = 0 ∧
      (∀ r ∈ Set.Ioo a b, 0 < hf r) ∧
      Set.range (fun t => (xf t, zf t)) =
        {q : ℝ × ℝ | q.1 ∈ Set.Icc a b ∧ (q.2 = zc + hf q.1 ∨ q.2 = zc - hf q.1)} := by
  have hxc : Continuous xf := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hzcont : Continuous zf := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  -- strict monotonicity on the arc
  have hmono : StrictMonoOn xf (Set.Icc t₁ t₂) := by
    intro s hs t ht hst
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope xf (fun t => 2 * qf t) hst
      hxc.continuousOn (fun u _ => hx u)
    have hq := hqpos ξ (by linarith [hs.1, hξ.1]) (by linarith [ht.2, hξ.2])
    have h1 : 0 < (xf t - xf s) / (t - s) := by rw [← hsl]; linarith
    have hts : 0 < t - s := by linarith
    have h2 := mul_pos h1 hts
    rw [div_mul_cancel₀ _ hts.ne'] at h2
    linarith
  have hmaps : ∀ t ∈ Set.Icc t₁ t₂, xf t ∈ Set.Icc a b := by
    intro t ht
    have h1 := hmono.monotoneOn ⟨le_rfl, h12.le⟩ ht ht.1
    have h2 := hmono.monotoneOn ht ⟨h12.le, le_rfl⟩ ht.2
    rw [hxa] at h1; rw [hxb] at h2
    exact ⟨h1, h2⟩
  have hsurj : ∀ r ∈ Set.Icc a b, ∃ t ∈ Set.Icc t₁ t₂, xf t = r := by
    intro r hr
    exact intermediate_value_Icc h12.le hxc.continuousOn
      (show r ∈ Set.Icc (xf t₁) (xf t₂) by rw [hxa, hxb]; exact hr)
  -- the inverse of x on the arc
  let fx : Set.Icc t₁ t₂ → Set.Icc a b := fun t => ⟨xf t, hmaps t t.2⟩
  have hfxc : Continuous fx := (hxc.comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective fx := by
    constructor
    · intro s t hst
      have : xf s = xf t := congrArg Subtype.val hst
      exact Subtype.ext (hmono.injOn s.2 t.2 this)
    · intro r
      obtain ⟨t, ht, hxt⟩ := hsurj r r.2
      exact ⟨⟨t, ht⟩, Subtype.ext hxt⟩
  let H := (show Continuous (Equiv.ofBijective fx hbij) from hfxc).homeoOfEquivCompactToT2
  let φ : ℝ → ℝ := fun r =>
    if hr : r ∈ Set.Icc a b then ((H.symm ⟨r, hr⟩ : Set.Icc t₁ t₂) : ℝ) else t₁
  have hφmem : ∀ r ∈ Set.Icc a b, φ r ∈ Set.Icc t₁ t₂ := by
    intro r hr
    simp only [φ, dif_pos hr]
    exact (H.symm ⟨r, hr⟩).2
  have hxφ : ∀ r ∈ Set.Icc a b, xf (φ r) = r := by
    intro r hr
    simp only [φ, dif_pos hr]
    exact congrArg Subtype.val (H.apply_symm_apply ⟨r, hr⟩)
  have hφx : ∀ t ∈ Set.Icc t₁ t₂, φ (xf t) = t := fun t ht =>
    hmono.injOn (hφmem _ (hmaps t ht)) ht (hxφ _ (hmaps t ht))
  have hφc : ContinuousOn φ (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_restrict]
    refine (continuous_subtype_val.comp H.symm.continuous).congr fun r => ?_
    show ((H.symm r : Set.Icc t₁ t₂) : ℝ) = φ r
    simp only [φ, dif_pos r.2]
  -- `z - z_c` has no zero inside the arc
  have hU : ∀ s, t₁ < s → s < t₂ → zf s ≠ zf t₁ := by
    intro s h1 h2 hs
    obtain ⟨ξ₁, hξ₁, hd₁⟩ := exists_hasDerivAt_eq_zero (f' := fun t => -(K - P * xf t / 2)) h1
      hzcont.continuousOn hs.symm (fun u _ => hz u)
    obtain ⟨ξ₂, hξ₂, hd₂⟩ := exists_hasDerivAt_eq_zero (f' := fun t => -(K - P * xf t / 2)) h2
      hzcont.continuousOn (by rw [hs, hz12]) (fun u _ => hz u)
    beta_reduce at hd₁ hd₂
    have e1 : xf ξ₁ = xf ξ₂ := by
      have : P * xf ξ₁ = P * xf ξ₂ := by linarith
      exact mul_left_cancel₀ hP this
    have := hmono ⟨hξ₁.1.le, (hξ₁.2.trans h2).le⟩ ⟨(h1.trans hξ₂.1).le, hξ₂.2.le⟩
      (hξ₁.2.trans hξ₂.1)
    linarith
  refine ⟨zf t₁, fun r => |zf (φ r) - zf t₁|, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_abs.comp_continuousOn ((hzcont.comp_continuousOn hφc).sub continuousOn_const)
  · have h1 := hφx t₁ ⟨le_rfl, h12.le⟩
    rw [hxa] at h1
    show |zf (φ a) - zf t₁| = 0
    rw [h1, sub_self, abs_zero]
  · have h1 := hφx t₂ ⟨h12.le, le_rfl⟩
    rw [hxb] at h1
    show |zf (φ b) - zf t₁| = 0
    rw [h1, hz12, sub_self, abs_zero]
  · intro r hr
    have hm := hφmem r ⟨hr.1.le, hr.2.le⟩
    have hx' := hxφ r ⟨hr.1.le, hr.2.le⟩
    have h1 : t₁ < φ r := lt_of_le_of_ne hm.1 (fun h => by
      rw [← h, hxa] at hx'; linarith [hr.1])
    have h2 : φ r < t₂ := lt_of_le_of_ne hm.2 (fun h => by
      rw [h, hxb] at hx'; linarith [hr.2])
    exact abs_pos.2 (sub_ne_zero.2 (hU _ h1 h2))
  · have hG : Function.Periodic (fun t => (xf t, zf t)) (2 * (t₂ - t₁)) := fun t => by
      simp only [Prod.mk.injEq]; exact hper t
    ext ⟨r, ζ⟩
    simp only [Set.mem_range, Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨t, hxt, hzt⟩
      obtain ⟨t', ht', hGt⟩ := hG.exists_mem_Ico (by linarith : 0 < 2 * (t₂ - t₁)) t t₁
      simp only [Prod.mk.injEq] at hGt
      rw [hGt.1] at hxt
      rw [hGt.2] at hzt
      by_cases hle : t' ≤ t₂
      · have hA : t' ∈ Set.Icc t₁ t₂ := ⟨ht'.1, hle⟩
        have hr := hmaps t' hA
        rw [hxt] at hr
        refine ⟨hr, ?_⟩
        rw [← hxt, hφx t' hA, ← hzt]
        rcases le_or_gt 0 (zf t' - zf t₁) with h | h
        · left; rw [abs_of_nonneg h]; ring
        · right; rw [abs_of_neg h]; ring
      · push_neg at hle
        obtain ⟨e1, e2⟩ := hrefl₂ (t' - t₂)
        rw [show t₂ + (t' - t₂) = t' by ring] at e1 e2
        have hA : t₂ - (t' - t₂) ∈ Set.Icc t₁ t₂ := ⟨by linarith [ht'.2], by linarith⟩
        have hr := hmaps _ hA
        rw [← e1, hxt] at hr
        refine ⟨hr, ?_⟩
        rw [← hxt, e1, hφx _ hA]
        have hz' : ζ = 2 * zf t₁ - zf (t₂ - (t' - t₂)) := by rw [← hzt]; linarith
        rw [hz']
        rcases le_or_gt 0 (zf (t₂ - (t' - t₂)) - zf t₁) with h | h
        · right; rw [abs_of_nonneg h]; ring
        · left; rw [abs_of_neg h]; ring
    · rintro ⟨hr, hζ⟩
      have hx' := hxφ r hr
      obtain ⟨e1, e2⟩ := hrefl₂ (t₂ - φ r)
      rw [show t₂ - (t₂ - φ r) = φ r by ring] at e1 e2
      rcases le_or_gt 0 (zf (φ r) - zf t₁) with h | h
      · rw [abs_of_nonneg h] at hζ
        rcases hζ with hζ | hζ
        · exact ⟨φ r, hx', by rw [hζ]; ring⟩
        · exact ⟨t₂ + (t₂ - φ r), by rw [e1, hx'], by rw [hζ]; linarith⟩
      · rw [abs_of_neg h] at hζ
        rcases hζ with hζ | hζ
        · exact ⟨t₂ + (t₂ - φ r), by rw [e1, hx'], by rw [hζ]; linarith⟩
        · exact ⟨φ r, hx', by rw [hζ]; ring⟩

/-- Combine an increasing arc between consecutive turns (`planar_arc`), closing
(`planar_close`), and the graphs (`planar_graph`). -/
theorem planar_assemble {c c' : ℝ → ℝ} {K P a b : ℝ} (hP : P ≠ 0) (hab : a < b)
    (hroot : ∀ r, a ≤ r → r ≤ b → (c r = 0 ↔ r = a ∨ r = b)) (hda : c' a ≠ 0) (hdb : c' b ≠ 0)
    {xf qf zf : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt xf (2 * qf t) t) (hq : ∀ t, HasDerivAt qf (c' (xf t)) t)
    (hz : ∀ t, HasDerivAt zf (-(K - P * xf t / 2)) t)
    (hE : ∀ t, qf t ^ 2 = c (xf t)) (hxab : ∀ t, a ≤ xf t ∧ xf t ≤ b)
    (hturn : ∀ t₀, ∃ t, t₀ ≤ t ∧ qf t = 0)
    (hrefl : ∀ t₁, qf t₁ = 0 → ∀ s, xf (t₁ + s) = xf (t₁ - s) ∧ qf (t₁ + s) = -qf (t₁ - s) ∧
      zf (t₁ + s) + zf (t₁ - s) = 2 * zf t₁)
    (hzb : BddAbove (Set.range zf) ∧ BddBelow (Set.range zf)) :
    ∃ (zc : ℝ) (hf : ℝ → ℝ), ContinuousOn hf (Set.Icc a b) ∧ hf a = 0 ∧ hf b = 0 ∧
      (∀ r ∈ Set.Ioo a b, 0 < hf r) ∧
      Set.range (fun t => (xf t, zf t)) =
        {q : ℝ × ℝ | q.1 ∈ Set.Icc a b ∧ (q.2 = zc + hf q.1 ∨ q.2 = zc - hf q.1)} := by
  obtain ⟨t₁, t₂, h12, h1, h2, hxa, hxb, hqpos⟩ := planar_arc hab hroot hda hdb hx hq hE hxab
    hturn (fun t₁ h s => ⟨(hrefl t₁ h s).1, (hrefl t₁ h s).2.1⟩)
  obtain ⟨hz12, hper⟩ := planar_close hrefl hzb h12 h1 h2
  exact planar_graph hP hab hx hz h12 hxa hxb hqpos hz12 hper
    (fun s => ⟨(hrefl t₂ h2 s).1, (hrefl t₂ h2 s).2.2⟩)

/-- An energy-zero orbit of `x'' = 2c'(x)` with bounded height `z' = -U(x)` traces two graphs over
`[a, b]` reflected in `z = z_c`. `U = K - P x / 2`, `c(r) = r F₀ - A² - r U(r)²`. -/
theorem planar_two_graphs {F₀ A K P x₀ a b : ℝ} (hP : P ≠ 0) (hF₀ : 0 < F₀) (hx₀ : x₀ < 0)
    (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2 = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (hsign : ∀ r, 0 < r → (0 ≤ r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2 ↔ a ≤ r ∧ r ≤ b))
    (hpos : ∀ r, a < r → r < b → 0 < r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2)
    (hsimple : ∀ r, r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2 = 0 →
      deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) r ≠ 0)
    (hda : 0 < deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) a)
    (hdb : deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) b < 0)
    {xf qf zf : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt xf (2 * qf t) t)
    (hq : ∀ t, HasDerivAt qf
      (deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) (xf t)) t)
    (hz : ∀ t, HasDerivAt zf (-(K - P * xf t / 2)) t)
    (hE : ∀ t, qf t ^ 2 = xf t * F₀ - A ^ 2 - xf t * (K - P * xf t / 2) ^ 2)
    (hxp : ∀ t, 0 < xf t) (hzb : BddAbove (Set.range zf) ∧ BddBelow (Set.range zf)) :
    ∃ (zc : ℝ) (hf : ℝ → ℝ), ContinuousOn hf (Set.Icc a b) ∧ hf a = 0 ∧ hf b = 0 ∧
      (∀ r ∈ Set.Ioo a b, 0 < hf r) ∧
      Set.range (fun t => (xf t, zf t)) =
        {q : ℝ × ℝ | q.1 ∈ Set.Icc a b ∧ (q.2 = zc + hf q.1 ∨ q.2 = zc - hf q.1)} := by
  have hxab : ∀ t, a ≤ xf t ∧ xf t ≤ b := fun t =>
    (hsign _ (hxp t)).1 (by rw [← hE t]; positivity)
  have hcc : Continuous (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) := by fun_prop
  have hcc' : Continuous (deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2)) := by
    have : deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) =
        fun r => F₀ - (K - P * r / 2) ^ 2 + r * P * (K - P * r / 2) :=
      funext fun r => deriv_cubic F₀ A K P r
    rw [this]; fun_prop
  have hca : a * F₀ - A ^ 2 - a * (K - P * a / 2) ^ 2 = 0 := (hroots a).2 (Or.inr (Or.inl rfl))
  have hcb : b * F₀ - A ^ 2 - b * (K - P * b / 2) ^ 2 = 0 := (hroots b).2 (Or.inr (Or.inr rfl))
  have hturn := planar_turn_after (c := fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2)
    hab hcc hcc' hca hcb hpos hda hdb hx hq hE hxab
  have hrefl : ∀ t₁, qf t₁ = 0 → ∀ s, xf (t₁ + s) = xf (t₁ - s) ∧ qf (t₁ + s) = -qf (t₁ - s) ∧
      zf (t₁ + s) + zf (t₁ - s) = 2 * zf t₁ := fun t₁ h0 s =>
    planar_reflect ha hab.le hx hq hz hxab h0 s
  have hroot : ∀ r, a ≤ r → r ≤ b →
      (r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2 = 0 ↔ r = a ∨ r = b) := by
    intro r h1 h2
    rw [hroots r]
    constructor
    · rintro (h | h | h)
      · exfalso; linarith
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  exact planar_assemble (c := fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) hP hab
    hroot hda.ne' hdb.ne hx hq hz hE hxab hturn hrefl hzb

end QS.IsodynamicJoin
