module

public import QS.Defs.PressureConic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The signed conic clock, including type 4/3. The pair (ξ, η) rotates
at angular speed 2ω even at turns. Its circle equation and the infinitely
many values of k² give the coefficient test `Orbit.independent`. -/

@[expose] public section

namespace QS.Conic

open Polynomial

noncomputable section

variable {J : Set ℝ} {d : PressureData} {a A ω l₀ : ℝ}

def ξ (d : PressureData) (A : ℝ) (l : ℝ) := d.kSq l - A
def η (d : PressureData) (ω : ℝ) (l : ℝ) := -(d.k l * deriv d.k l) / ω

/-- Conic coordinates with `ξ = k² − A` and `η = −k Dk/ω`. -/
structure Orbit (d : PressureData) (J : Set ℝ) (A ω : ℝ) : Prop where
  large : 1 < A
  ne : ω ≠ 0
  norm : ∀ l ∈ J, ξ d A l ^ 2 + η d ω l ^ 2 = A ^ 2 - 1
  spin : ∀ l ∈ J, HasDerivAt (ξ d A) (-(2 * ω * η d ω l)) l ∧
    HasDerivAt (η d ω) (2 * ω * ξ d A l) l

theorem orbit (h : d.RegularOn J) (hc : d.HasConicTypeOn J a A ω l₀) : Orbit d J A ω := by
  obtain ⟨_, hA, hw, _, hC⟩ := hc
  let θ := fun l => 2 * ω * (l - l₀)
  let B := Real.sqrt (A ^ 2 - 1)
  have hd (l : ℝ) : HasDerivAt θ (2 * ω) l := by
    simpa only [mul_one] using (((hasDerivAt_id' l).sub_const l₀).const_mul (2 * ω))
  have hx (l : ℝ) (hl : l ∈ J) : ξ d A l = B * Real.cos (θ l) := by
    rw [ξ, (hC l hl).1, add_sub_cancel_left]
  have hdx (l : ℝ) (hl : l ∈ J) :
      HasDerivAt (ξ d A) (B * (-Real.sin (θ l) * (2 * ω))) l :=
    ((hd l).cos.const_mul B).congr_of_eventuallyEq ((h.isOpen.eventually_mem hl).mono hx)
  have hy (l : ℝ) (hl : l ∈ J) : η d ω l = B * Real.sin (θ l) := by
    have hk := ((h.curvature.differentiableOn (by simp)) l hl).differentiableAt
      (h.isOpen.mem_nhds hl)
    have hv : HasDerivAt (ξ d A) ((2 : ℕ) * d.k l ^ (2 - 1) * deriv d.k l) l :=
      (hk.hasDerivAt.pow 2).sub_const A
    have he := hv.unique (hdx l hl)
    norm_num at he
    rw [η, div_eq_iff hw]
    linear_combination -he / 2
  refine ⟨hA, hw, ?_, ?_⟩
  · intro l hl
    rw [hx l hl, hy l hl, mul_pow, mul_pow, ← mul_add, add_comm (Real.cos _ ^ 2),
      Real.sin_sq_add_cos_sq, mul_one]
    exact Real.sq_sqrt (by nlinarith)
  · intro l hl
    constructor
    · rw [hy l hl]
      convert hdx l hl using 1
      ring
    · have hv : HasDerivAt (η d ω) (B * (Real.cos (θ l) * (2 * ω))) l :=
        ((hd l).sin.const_mul B).congr_of_eventuallyEq ((h.isOpen.eventually_mem hl).mono hy)
      rw [hx l hl]
      convert hv using 1
      ring

theorem Orbit.sq (h : Orbit d J A ω) {l : ℝ} (hl : l ∈ J) :
    η d ω l ^ 2 = 2 * A * d.kSq l - d.kSq l ^ 2 - 1 := by
  have hv := h.norm l hl
  unfold ξ at hv
  linear_combination hv

theorem Orbit.nonzero (h : Orbit d J A ω) (l : ℝ) (hl : l ∈ J) :
    ξ d A l ^ 2 + η d ω l ^ 2 ≠ 0 := by
  rw [h.norm l hl]
  nlinarith [h.large]

/-- If K were constant, both coordinates would vanish by the spin equations. -/
theorem Orbit.infinite (ho : Orbit d J A ω) (h : d.RegularOn J)
    (hne : J.Nonempty) (hj : IsPreconnected J) : (d.kSq '' J).Infinite := by
  have hc : ContinuousOn d.kSq J := h.curvature.continuousOn.pow 2
  apply (hj.image d.kSq hc).infinite_of_nontrivial
  obtain ⟨t, ht⟩ := hne
  by_contra hn
  have hx (l : ℝ) (hl : l ∈ J) : ξ d A l = ξ d A t :=
    congrArg (· - A) (show d.kSq l = d.kSq t from by
      by_contra he
      exact hn ⟨_, Set.mem_image_of_mem _ hl, _, Set.mem_image_of_mem _ ht, he⟩)
  have hcst {f : ℝ → ℝ} {x y : ℝ} (hf : ∀ l ∈ J, f l = x) {l : ℝ} (hl : l ∈ J)
      (hd : HasDerivAt f y l) : y = 0 :=
    hd.unique ((hasDerivAt_const l x).congr_of_eventuallyEq ((h.isOpen.eventually_mem hl).mono hf))
  have hw := mul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) ho.ne
  have hy (l : ℝ) (hl : l ∈ J) : η d ω l = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp (hcst hx hl (ho.spin l hl).1))).resolve_left hw
  have hz := (mul_eq_zero.mp (hcst hy ht (ho.spin t ht).2)).resolve_left hw
  exact ho.nonzero t ht (by rw [hy t ht, hz]; norm_num)

theorem Orbit.independent (ho : Orbit d J A ω) (hi : (d.kSq '' J).Infinite)
    {p q : ℝ[X]} (hz : ∀ l ∈ J, p.eval (d.kSq l) + η d ω l * q.eval (d.kSq l) = 0) :
    p = 0 ∧ q = 0 := by
  have he : p ^ 2 = (C (2 * A) * X - X ^ 2 - 1) * q ^ 2 := by
    apply eq_of_infinite_eval_eq
    apply hi.mono
    rintro _ ⟨l, hl, rfl⟩
    change eval _ _ = eval _ _
    rw [eval_pow, eval_mul, eval_sub, eval_sub, eval_mul, eval_C, eval_X,
      eval_pow, eval_X, eval_one, eval_pow, ← ho.sq hl]
    rw [eq_neg_of_add_eq_zero_left (hz l hl), neg_sq, mul_pow]
  have hneg (x : ℝ) (hx : x < 0) : p.eval x = 0 ∧ q.eval x = 0 := by
    have hh := congrArg (eval x) he
    simp only [eval_pow, eval_mul, eval_sub, eval_C, eval_X, eval_one] at hh
    have hf : 2 * A * x - x ^ 2 - 1 < 0 := by
      have ha : 0 < A := lt_trans zero_lt_one ho.large
      nlinarith [mul_neg_of_pos_of_neg ha hx]
    have hq : q.eval x = 0 := by
      by_contra hne
      exact (sq_nonneg _).not_gt (hh.trans_lt (mul_neg_of_neg_of_pos hf (sq_pos_of_ne_zero hne)))
    rw [hq, zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
    exact ⟨sq_eq_zero_iff.mp hh, hq⟩
  constructor <;> apply eq_of_infinite_eval_eq <;> apply (Set.Iio_infinite (0 : ℝ)).mono
  · exact fun x hx => (hneg x hx).1.trans (eval_zero.symm)
  · exact fun x hx => (hneg x hx).2.trans (eval_zero.symm)

end

end QS.Conic
