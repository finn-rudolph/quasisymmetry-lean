module

public import QS.Proofs.JoinCarlemanFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
/-! Final absorption. P and Y are squared norms, X is the squared gradient
and Hessian. The constants a, l in the directional estimates are fixed before
choosing the elliptic gain A. No limit in two parameters is used. -/

public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff


variable {o : E3} {r φ : Scalar} {P Y T Q X D : Scalar} {C : ℝ}

private theorem combine_arith {a l C s p y t q x : ℝ}
    (ha : 1 ≤ a) (hs : 0 < s) (hs' : s ≤ 1) (hp : 0 ≤ p)
    (ht : t ≤ C * (x + (p + y))) (hq : q ≤ C * (x + (p + y))) :
    s * (p + y) - (((4 * a ^ 2 + a + 1) * l ^ 2 + (1 + a)) * C) * s ^ 2 *
        (x + (p + y)) ≤
    (4 * a ^ 2 + a + 1) * (p - l ^ 2 * s ^ 2 * t) +
      (s * y - ((4 * a ^ 2 + a) * p + (1 + a) * s ^ 2 * q)) := by
  have ha0 : 0 < a := by linarith
  linear_combination (4 * a ^ 2 + a + 1) * l ^ 2 * s ^ 2 * ht +
    (1 + a) * s ^ 2 * hq + p * hs'

private theorem absorb_arith {s k C p y x d : ℝ}
    (hs : 0 < s) (hs' : 2 * k * s ≤ 1) (hc : 1 ≤ C) (hp : 0 ≤ p)
    (hy : 0 ≤ y) (hd : d ≤ C * (p + y)) :
    s ^ 4 * p ≤ 2 * (C + 1) * s ^ 3 * (s * (p + y) - k * s ^ 2 * (x + (p + y))) +
      (2 * (C + 1) * k * s ^ 5 * x - s ^ 4 * d) := by
  have hc0 : 0 < C := by linarith
  linear_combination (C + 1) * s ^ 4 * (p + y) * hs' + s ^ 4 * hd + s ^ 4 * hy

theorem absorb (P Y T Q X D : Scalar) (hp : ∀ x, 0 ≤ P x) (hy : ∀ x, 0 ≤ Y x)
    (hc : 1 ≤ C) (a l : ℝ) (ha : 1 ≤ a)
    (hb : ∀ᶠ x in 𝓝 o,
       T x ≤ C * (X x + (P x + Y x)) ∧ Q x ≤ C * (X x + (P x + Y x)) ∧
       D x ≤ C * (P x + Y x)) :
    ∃ A : ℝ, 0 < A ∧ ∀ φ : Scalar,
      Gain r φ o (fun s x => P x - l ^ 2 * s ^ 2 * T x) →
      Gain r φ o (fun s x => s * Y x -
        ((4 * a ^ 2 + a) * P x + (1 + a) * s ^ 2 * Q x)) →
      Gain r φ o (fun s x => A * s ^ 5 * X x - s ^ 4 * D x) →
      Gain r φ o (fun s x => s ^ 4 * P x) := by
  let k := ((4 * a ^ 2 + a + 1) * l ^ 2 + (1 + a)) * C
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < C := by linarith
  refine ⟨2 * (C + 1) * k, by dsimp [k]; positivity, ?_⟩
  intro φ ht hm he
  have g : Gain r φ o (fun s x => s * (P x + Y x) - k * s ^ 2 * (X x + (P x + Y x))) := by
    apply ((ht.scale (fun _ => 4 * a ^ 2 + a + 1) continuousAt_const
      (fun _ _ => by positivity)).add hm).mono
    filter_upwards [continuousAt_snd.eventually hb, continuousAt_fst.eventually
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with p h hs' hs
    exact combine_arith ha hs (le_of_lt hs') (hp _) h.1 h.2.1
  apply ((g.scale (fun s => 2 * (C + 1) * s ^ 3) (by fun_prop)
    (fun _ hs => by positivity)).add he).mono
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, 2 * k * s < 1 :=
    (show ContinuousAt (fun s => 2 * k * s) 0 by fun_prop).eventually (gt_mem_nhds (by simp))
  filter_upwards [continuousAt_snd.eventually hb, continuousAt_fst.eventually hsmall]
    with p h hs' hs
  exact absorb_arith hs hs'.le hc (hp _) (hy _) h.2.2

/-- Apply the bounds for the three scalar operators to a finite family of
fields. The two central directional data are specified before choosing φ. -/
theorem reduce_to_elliptic {ι : Type} [Fintype ι] {v : ι → Field}
    {W : Set E3} {B L : Field} {u : Scalar}
    (hW : IsOpen W) (ho : o ∈ W)
    (hB : ContDiffOn ℝ ∞ B W) (hdiv : ∀ x ∈ W, divergence B x = 0)
    (hL : ContDiffOn ℝ ∞ L W) (hr : ContDiffOn ℝ ∞ r W)
    (hf : ∀ i, ContDiffOn ℝ ∞ (v i) W) (hv : ∀ i, Vanishes r o (v i))
    (hc : 1 ≤ C)
    (hb : ∀ᶠ x in 𝓝 o,
       cost L v x ≤ C * (energy u x + (mass v x + cost B v x)) ∧
       cost₂ B v x ≤ C * (energy u x + (mass v x + cost B v x)) ∧
       lap u x ^ 2 ≤ C * (mass v x + cost B v x))
    {d : ℝ} (hd : d ≠ 0) (m : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ φ : Scalar, ContDiffOn ℝ ∞ φ W →
      along L φ o = d → along B (along B φ) o = m →
      Gain r φ o (fun s x => A * s ^ 5 * energy u x - s ^ 4 * lap u x ^ 2) →
      Gain r φ o (fun s x => s ^ 4 * mass v x) := by
  let a := 1 + |m|
  have ha : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  obtain ⟨A, hA, h⟩ := absorb (r := r) (mass v) (cost B v) (cost L v) (cost₂ B v)
    (energy u) (fun x => lap u x ^ 2) (mass_nonneg _) (mass_nonneg _) hc a (2/d) ha hb
  refine ⟨A, hA, ?_⟩
  intro φ hφ h₁ h₂ he
  apply h φ _ _ he
  · apply transport_sum hW ho hL hφ hf hv
    rw [h₁, div_mul_cancel₀ _ hd]
    norm_num
  · apply magnetic_sum hW ho hB hdiv hφ hr hf hv _ ha
    rw [h₂]
    dsimp [a]
    linarith [neg_le_abs m, abs_nonneg m]

end QS.JoinCarleman
