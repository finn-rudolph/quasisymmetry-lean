module

public import QS.Lib.ActiveClockFieldForms
public import QS.Lib.ParticularPlaceFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lower terms for the high-spin comparisons at k infinity.
Weight k by 1, tilt, shifted rate and differentiation by a, spin by b.
All other inputs including every oscillator are bounded. -/

@[expose] public section

namespace QS.ClockExclusion.Weight

open Cert ActiveClock MomentField PressurePlace.Face

noncomputable section

def curvature (i : ℕ) : ℤ := if i = 0 then 1 else if i = 1 then -1 else 0
def rate (i : ℕ) : ℤ :=
  if i < 4 then 0 else if i = 4 then 1 else if i < 12 then (i:ℤ)-4
  else if i < 19 then (i:ℤ)-12 else 0
def spin (i : ℕ) : ℤ := if 12 ≤ i ∧ i < 19 then 1 else 0

def cost (a b : ℚ) (i : ℕ) : ℚ :=
  curvature i + a * rate i + b * spin i

def total (a b : ℚ) (m : ℕ) : ℚ :=
  deg curvature m + a * deg rate m + b * deg spin m

theorem deg_large (w : ℕ → ℤ) (hw : ∀ i, 19 ≤ i → w i = 0)
    (m n : ℕ) (hn : 19 ≤ n) : degN w m n = deg w m := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ i hi ih => rw [degN,hw i hi,zero_mul,add_zero,ih]

variable {K : Type*} [Field K] {o : K → ℚ} {z : ℕ → K} {a b : ℚ}

theorem bound (ho : IsOrder o) (h : ∀ i, OrdGe o (z i) (-cost a b i)) (m : ℕ) :
    OrdGe o (mono z m) (-total a b m) := by
  have hb (n : ℕ) : OrdGe o (∏ i ∈ Finset.range n, z i ^ digit m i)
      (-(degN curvature m n + a*degN rate m n + b*degN spin m n : ℚ)) := by
    induction n with
    | zero => simpa [degN] using (OrdGe.of_eq ho.one)
    | succ n ih =>
      rw [Finset.prod_range_succ,degN,degN,degN]
      convert ho.ge_mul ih (ho.ge_pow (h n) (digit m n)) using 1
      unfold cost
      push_cast
      ring
  rw [mono_eq_prod _ (le_max_left m 19)]
  have e := hb (max m 19)
  rw [deg_large curvature (by intro i hi; unfold curvature; split_ifs <;> omega) _ _
      (le_max_right m 19),
    deg_large rate (by intro i hi; unfold rate; split_ifs <;> omega) _ _ (le_max_right m 19),
    deg_large spin (by intro i hi; unfold spin; split_ifs <;> omega) _ _ (le_max_right m 19)] at e
  exact e

/-- The five bounding rays are (1,0,1), (0,1,1), (1,1,1),
(1,0,2), (0,1,2). Strictness on the relative interior of the upper
edge suffices even when b = 2 + 2a. -/
def lower (j : ℤ) (m : ℕ) : Bool :=
  let k := -deg curvature m
  let d := 2 - deg rate m
  let y := j - deg spin m
  decide (0 ≤ k+y ∧ 0 ≤ d+y ∧ 0 ≤ k+d+y ∧ 0 ≤ k+2*y ∧
    0 ≤ d+2*y ∧ 0 < k+d+4*y)

structure Range (a b : ℚ) : Prop where
  positive : 0 < a
  heavy : 1 < b
  above : a < b
  upper : b ≤ 2 + 2*a

private theorem strict (h : Range a b) (k d y : ℚ)
    (hh : 0 ≤ k+y ∧ 0 ≤ d+y ∧ 0 ≤ k+d+y ∧ 0 ≤ k+2*y ∧
      0 ≤ d+2*y ∧ 0 < k+d+4*y) : 0 < k+a*d+b*y := by
  obtain ⟨ha,hb,hba,hu⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hh
  rcases le_or_gt y 0 with hy|hy
  · have he : 0 < k+2*y + a*(d+2*y) := by
      rcases h₄.eq_or_lt with he|he
      · exact add_pos_of_nonneg_of_pos h₄ (mul_pos ha (by linarith))
      exact add_pos_of_pos_of_nonneg he (mul_nonneg ha.le h₅)
    nlinarith [mul_le_mul_of_nonpos_right hu hy]
  rcases le_total a 1 with hl|hl
  · nlinarith [mul_pos (sub_pos.mpr hb) hy,mul_nonneg (sub_nonneg.mpr hl) h₁,
      mul_nonneg ha.le h₃]
  nlinarith [mul_pos (sub_pos.mpr hba) hy,mul_nonneg (sub_nonneg.mpr hl) h₂]

theorem lower_lt {j : ℤ} {m : ℕ} (h : Range a b) (hl : lower j m = true) :
    total a b m < 2*a + j*b := by
  simp only [lower,decide_eq_true_eq] at hl
  have hs := strict h (-(deg curvature m:ℚ)) (2-deg rate m) (j-deg spin m:ℚ)
    (by exact_mod_cast hl)
  unfold total
  linarith

theorem remainder (ho : IsOrder o) (hc : ∀ i : ℤ, OrdGe o (i:K) 0)
    (hz : ∀ i, OrdGe o (z i) (-cost a b i)) (h : Range a b) {j : ℤ} {p : CPoly}
    (hl : p.all (fun e => lower j e.2) = true) :
    Higher o (eval z p) (-(2*a + j*b)) := by
  induction p with
  | nil => rw [eval_nil]; exact .zero _ _
  | cons e p ih =>
    rw [List.all_cons,Bool.and_eq_true] at hl
    rw [eval_cons]
    exact (Higher.of_ge (ho.ge_mul (hc e.1) (bound ho hz e.2))
      (by rw [zero_add]; exact neg_lt_neg (lower_lt h hl.1))).add ho (ih hl.2)

def check (j : ℤ) (p : CPoly) (f : Form) : Bool :=
  f.ok && (addP p (negP f.code)).all (fun e => lower j e.2)

theorem check_sound (ho : IsOrder o) (hc : ∀ i : ℤ, OrdGe o (i:K) 0)
    (hz : ∀ i, OrdGe o (z i) (-cost a b i)) (h : Range a b) {j : ℤ} {p : CPoly}
    {f : Form} (hl : check j p f = true) (he : eval z p = 0) :
    Higher o (f.val z) (-(2*a + j*b)) := by
  rw [check,Bool.and_eq_true] at hl
  have hh := (remainder ho hc hz h hl.2).neg ho
  rw [eval_addP,eval_negP,he,zero_add,neg_neg,Form.eval_code _ _ hl.1] at hh
  exact hh

end
end QS.ClockExclusion.Weight
