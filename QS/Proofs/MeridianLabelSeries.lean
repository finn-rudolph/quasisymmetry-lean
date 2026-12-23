module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The coefficient recurrence of the planar label for `Ψ = v²`.

Write `ζ = x + i y` and `v = Σ c a b ζ^a ζ̄^b`. Since `x = (ζ + ζ̄)/2`, `Δ = 4 ∂ ∂̄` and
`∂ₓ = ∂ + ∂̄`, the coefficient of `ζ^a ζ̄^b` in `(1 + x) (Ψ_xx + Ψ_yy) - Ψ_x - 16 (1 + x)³ v`,
`Ψ = v²`, is `resid c a b` (`P = cmul c c` is the coefficient array of `Ψ`):
`4 (a+1)(b+1) P(a+1, b+1) + (2a - 1)(b+1) P(a, b+1) + (a+1)(2b - 1) P(a+1, b) - src c a b`,
where `src c` is the coefficient array of `16 (1 + x)³ v = 2 (2 + ζ + ζ̄)³ v`.

With `c = e0 + w`, `e0 = ζ ζ̄ = x² + y²` and `w` of degree `≥ 3`, the linear part of `resid`
at degree `m = a + b` is the diagonal `8 (ab + m - 1) w a b`. It is positive for `m ≥ 2`. The
rest of `resid c a b` only involves `w` in degrees `< m` (`resid_split`). So `w` is defined
degree by degree (`trunc`, `wcoef`), and `coef = e0 + wcoef` is a formal solution:
`resid coef a b = 0` for all `a b` (`resid_coef`). It is symmetric (`coef_symm`), hence real:
`Σ coef a b ζ^a ζ̄^b` is real for real `x, y`.

Only finite sums occur here; convergence is in `MeridianLabelBound`, evaluation in
`MeridianLabelExists`. -/

@[expose] public section

namespace QS.MeridianLabel

open Finset

/-- The coefficient array of a product (Cauchy product in `ζ^a ζ̄^b`). -/
def cmul (f g : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), f i j * g (a - i) (b - j)

/-- The coefficient array of `ζ^α ζ̄^β · f`. -/
def sh (f : ℕ → ℕ → ℝ) (α β a b : ℕ) : ℝ := if α ≤ a ∧ β ≤ b then f (a - α) (b - β) else 0

/-- `2 (2 + ζ + ζ̄)³ f` without the term `16 f`. -/
def srcLow (f : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  24 * (sh f 1 0 a b + sh f 0 1 a b) + 12 * (sh f 2 0 a b + sh f 0 2 a b) + 24 * sh f 1 1 a b +
    2 * (sh f 3 0 a b + sh f 0 3 a b) + 6 * (sh f 2 1 a b + sh f 1 2 a b)

/-- The coefficient array of `16 (1 + x)³ f = 2 (2 + ζ + ζ̄)³ f`. -/
def src (f : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ := 16 * f a b + srcLow f a b

/-- The coefficient array of `(1 + x) (P_xx + P_yy) - P_x - 16 (1 + x)³ f`. -/
def op (P f : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  4 * ((a : ℝ) + 1) * ((b : ℝ) + 1) * P (a + 1) (b + 1) +
    (2 * (a : ℝ) - 1) * ((b : ℝ) + 1) * P a (b + 1) +
    ((a : ℝ) + 1) * (2 * (b : ℝ) - 1) * P (a + 1) b - src f a b

/-- **The residual** of the planar label equation for `Ψ = v²` at `ζ^a ζ̄^b`, for
`v = Σ c a b ζ^a ζ̄^b`. -/
def resid (c : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ := op (cmul c c) c a b

/-- `ζ ζ̄ = x² + y²`. -/
def e0 (a b : ℕ) : ℝ := if a = 1 ∧ b = 1 then 1 else 0

/-- The part of the linearization at `e0` of lower degree. -/
def lowerLin (f : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  2 * (2 * (a : ℝ) - 1) * ((b : ℝ) + 1) * sh f 1 0 a b +
    2 * ((a : ℝ) + 1) * (2 * (b : ℝ) - 1) * sh f 0 1 a b - srcLow f a b

/-- The value forced at `ζ^a ζ̄^b` by the lower degrees `f`. -/
noncomputable def step (f : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  -(lowerLin f a b + op (cmul f f) 0 a b + op (cmul e0 e0) e0 a b) /
    (8 * ((a : ℝ) * b + a + b - 1))

/-- `trunc n` is `w` in the degrees `< n`, and `0` above. -/
noncomputable def trunc : ℕ → ℕ → ℕ → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => fun a b => if a + b = n then (if n < 3 then 0 else step (trunc n) a b) else trunc n a b

/-- The coefficients of `w = v - (x² + y²)`. -/
noncomputable def wcoef (a b : ℕ) : ℝ := trunc (a + b + 1) a b

/-- **The formal label**: `v = Σ coef a b ζ^a ζ̄^b`. -/
noncomputable def coef (a b : ℕ) : ℝ := e0 a b + wcoef a b

/-! ### Truncations -/

theorem trunc_succ (n a b : ℕ) :
    trunc (n + 1) a b = if a + b = n then (if n < 3 then 0 else step (trunc n) a b)
      else trunc n a b := by
  simp only [trunc]

theorem wcoef_eq (a b : ℕ) :
    wcoef a b = if a + b < 3 then 0 else step (trunc (a + b)) a b := by
  rw [wcoef, trunc_succ, if_pos rfl]

theorem trunc_eq (n a b : ℕ) : trunc n a b = if a + b < n then wcoef a b else 0 := by
  induction n with
  | zero => simp [trunc]
  | succ n ih =>
    by_cases h : a + b = n
    · subst h
      rw [if_pos (Nat.lt_succ_self _)]
      rfl
    · rw [trunc_succ, if_neg h, ih]
      by_cases h' : a + b < n
      · rw [if_pos h', if_pos (by omega)]
      · rw [if_neg h', if_neg (by omega)]

theorem wcoef_low {a b : ℕ} (h : a + b < 3) : wcoef a b = 0 := by
  rw [wcoef_eq, if_pos h]

theorem trunc_low (n : ℕ) {a b : ℕ} (h : a + b < 3) : trunc n a b = 0 := by
  rw [trunc_eq]; split_ifs <;> simp [wcoef_low h]

theorem trunc_of_lt {n a b : ℕ} (h : a + b < n) : trunc n a b = wcoef a b := by
  rw [trunc_eq, if_pos h]

theorem sh_trunc {n a b : ℕ} (hab : a + b ≤ n) (α β : ℕ) (hαβ : 1 ≤ α + β) :
    sh (trunc n) α β a b = sh wcoef α β a b := by
  unfold sh
  split_ifs with h
  · exact trunc_of_lt (by omega)
  · rfl

theorem srcLow_trunc {n a b : ℕ} (hab : a + b ≤ n) : srcLow (trunc n) a b = srcLow wcoef a b := by
  have H := sh_trunc hab
  simp only [srcLow, H 1 0 (by norm_num), H 0 1 (by norm_num), H 2 0 (by norm_num),
    H 0 2 (by norm_num), H 1 1 (by norm_num), H 3 0 (by norm_num), H 0 3 (by norm_num),
    H 2 1 (by norm_num), H 1 2 (by norm_num)]

theorem lowerLin_trunc {n a b : ℕ} (hab : a + b ≤ n) :
    lowerLin (trunc n) a b = lowerLin wcoef a b := by
  have H := sh_trunc hab
  simp only [lowerLin, srcLow_trunc hab, H 1 0 (by norm_num), H 0 1 (by norm_num)]

theorem cmul_trunc {n A B : ℕ} (h : A + B ≤ n + 2) :
    cmul (trunc n) (trunc n) A B = cmul wcoef wcoef A B := by
  unfold cmul
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  by_cases h1 : i + j < 3
  · simp [trunc_low n h1, wcoef_low h1]
  by_cases h2 : A - i + (B - j) < 3
  · simp [trunc_low n h2, wcoef_low h2]
  rw [trunc_of_lt (by omega), trunc_of_lt (by omega)]

theorem op_cmul_trunc {n a b : ℕ} (hab : a + b ≤ n) :
    op (cmul (trunc n) (trunc n)) 0 a b = op (cmul wcoef wcoef) 0 a b := by
  simp only [op, cmul_trunc (show a + 1 + (b + 1) ≤ n + 2 by omega),
    cmul_trunc (show a + (b + 1) ≤ n + 2 by omega), cmul_trunc (show a + 1 + b ≤ n + 2 by omega)]

/-! ### Products with `e0` -/

theorem cmul_comm (f g : ℕ → ℕ → ℝ) (a b : ℕ) : cmul f g a b = cmul g f a b := by
  unfold cmul
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [show a + 1 - 1 - i = a - i by omega, show b + 1 - 1 - j = b - j by omega,
    show a - (a - i) = i by omega, show b - (b - j) = j by omega, mul_comm]

theorem cmul_e0 (f : ℕ → ℕ → ℝ) (a b : ℕ) : cmul e0 f a b = sh f 1 1 a b := by
  unfold cmul sh
  have hrow : ∀ i ∈ range (a + 1), i ≠ 1 →
      ∑ j ∈ range (b + 1), e0 i j * f (a - i) (b - j) = 0 := fun i _ hi =>
    sum_eq_zero fun j _ => by simp [e0, hi]
  by_cases ha : 1 ≤ a
  · rw [sum_eq_single_of_mem 1 (mem_range.2 (by omega)) hrow]
    by_cases hb : 1 ≤ b
    · rw [sum_eq_single_of_mem 1 (mem_range.2 (by omega)) fun j _ hj => by simp [e0, hj],
        if_pos ⟨ha, hb⟩]
      simp [e0]
    · rw [if_neg (by omega)]
      refine sum_eq_zero fun j hj => ?_
      rw [mem_range] at hj
      simp [e0, show j ≠ 1 by omega]
  · rw [if_neg (by omega)]
    refine sum_eq_zero fun i hi => hrow i hi ?_
    rw [mem_range] at hi
    omega

theorem e0_sq (a b : ℕ) : cmul e0 e0 a b = if a = 2 ∧ b = 2 then 1 else 0 := by
  rw [cmul_e0]
  unfold sh e0
  split_ifs <;> first | rfl | (exfalso; omega)

theorem cmul_add_add (f g : ℕ → ℕ → ℝ) (a b : ℕ) :
    cmul (fun i j => f i j + g i j) (fun i j => f i j + g i j) a b =
      cmul f f a b + cmul f g a b + cmul g f a b + cmul g g a b := by
  unfold cmul
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem cmul_coef (a b : ℕ) :
    cmul coef coef a b = cmul e0 e0 a b + 2 * sh wcoef 1 1 a b + cmul wcoef wcoef a b := by
  rw [show coef = fun i j => e0 i j + wcoef i j from rfl, cmul_add_add, cmul_comm wcoef e0,
    cmul_e0 wcoef]
  ring

theorem sh_add (f g : ℕ → ℕ → ℝ) (α β a b : ℕ) :
    sh (fun i j => f i j + g i j) α β a b = sh f α β a b + sh g α β a b := by
  unfold sh; split_ifs <;> simp

theorem srcLow_add (f g : ℕ → ℕ → ℝ) (a b : ℕ) :
    srcLow (fun i j => f i j + g i j) a b = srcLow f a b + srcLow g a b := by
  simp only [srcLow, sh_add]; ring

/-- **The splitting of the residual**: the diagonal `8 (ab + a + b - 1)` at the top degree, and
lower degrees. -/
theorem resid_split (a b : ℕ) :
    resid coef a b = op (cmul e0 e0) e0 a b +
      8 * ((a : ℝ) * b + a + b - 1) * wcoef a b + lowerLin wcoef a b +
      op (cmul wcoef wcoef) 0 a b := by
  have h11 : sh wcoef 1 1 (a + 1) (b + 1) = wcoef a b := by simp [sh]
  have h10 : sh wcoef 1 1 a (b + 1) = sh wcoef 1 0 a b := by
    unfold sh; split_ifs <;> first | rfl | (exfalso; omega)
  have h01 : sh wcoef 1 1 (a + 1) b = sh wcoef 0 1 a b := by
    unfold sh; split_ifs <;> first | rfl | (exfalso; omega)
  have hs : src coef a b = src e0 a b + src wcoef a b := by
    simp only [src, show coef = fun i j => e0 i j + wcoef i j from rfl, srcLow_add]; ring
  have hz : src (0 : ℕ → ℕ → ℝ) a b = 0 := by simp [src, srcLow, sh]
  simp only [resid, op, cmul_coef, hs, hz, h11, h10, h01]
  simp only [lowerLin, src]
  ring

/-! ### The formal identity -/

theorem lowerLin_low {a b : ℕ} (h : a + b < 3) : lowerLin wcoef a b = 0 := by
  have hsh : ∀ α β, sh wcoef α β a b = 0 := fun α β => by
    unfold sh; split_ifs
    · exact wcoef_low (by omega)
    · rfl
  simp [lowerLin, srcLow, hsh]

theorem cmul_w_low {A B : ℕ} (h : A + B < 6) : cmul wcoef wcoef A B = 0 := by
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  rw [mem_range] at hi hj
  by_cases h1 : i + j < 3
  · rw [wcoef_low h1, zero_mul]
  · rw [wcoef_low (a := A - i) (b := B - j) (by omega), mul_zero]

theorem op_w_low {a b : ℕ} (h : a + b < 3) : op (cmul wcoef wcoef) 0 a b = 0 := by
  simp [op, src, srcLow, sh, cmul_w_low (show a + 1 + (b + 1) < 6 by omega),
    cmul_w_low (show a + (b + 1) < 6 by omega), cmul_w_low (show a + 1 + b < 6 by omega)]

theorem op_e0_low {a b : ℕ} (h : a + b < 3) : op (cmul e0 e0) e0 a b = 0 := by
  have ha : a < 3 := by omega
  have hb : b < 3 := by omega
  interval_cases a <;> interval_cases b <;> first
    | omega
    | (simp [op, src, srcLow, sh, e0_sq, e0] <;> norm_num)

private theorem mul_neg_div_self {D X : ℝ} (hD : D ≠ 0) : D * (-X / D) = -X := by
  field_simp

/-- **The formal identity**: `coef` solves the planar label equation for `Ψ = v²` coefficientwise. -/
theorem resid_coef (a b : ℕ) : resid coef a b = 0 := by
  rw [resid_split]
  by_cases h : a + b < 3
  · rw [op_e0_low h, wcoef_low h, lowerLin_low h, op_w_low h]; ring
  · have hd : (8 * ((a : ℝ) * b + a + b - 1)) ≠ 0 := by
      have : (3 : ℝ) ≤ a + b := by exact_mod_cast (show 3 ≤ a + b by omega)
      have : (0 : ℝ) ≤ a * b := by positivity
      intro h0; linarith
    rw [wcoef_eq, if_neg h, step, lowerLin_trunc le_rfl, op_cmul_trunc le_rfl,
      mul_neg_div_self hd]
    ring

/-! ### Symmetry -/

/-- A symmetric coefficient array: `Σ f a b ζ^a ζ̄^b` is real for real `x, y`. -/
def IsSymm (f : ℕ → ℕ → ℝ) : Prop := ∀ a b, f a b = f b a

theorem sh_swap {f : ℕ → ℕ → ℝ} (hf : IsSymm f) (α β a b : ℕ) :
    sh f α β b a = sh f β α a b := by
  unfold sh
  by_cases h : α ≤ b ∧ β ≤ a
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩, hf]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.2, h'.1⟩]

theorem srcLow_swap {f : ℕ → ℕ → ℝ} (hf : IsSymm f) (a b : ℕ) :
    srcLow f b a = srcLow f a b := by
  simp only [srcLow, sh_swap hf]; ring

theorem lowerLin_swap {f : ℕ → ℕ → ℝ} (hf : IsSymm f) (a b : ℕ) :
    lowerLin f b a = lowerLin f a b := by
  simp only [lowerLin, srcLow_swap hf, sh_swap hf]; ring

theorem cmul_swap {f : ℕ → ℕ → ℝ} (hf : IsSymm f) (a b : ℕ) : cmul f f b a = cmul f f a b := by
  unfold cmul
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hf j i, hf (b - j) (a - i)]

theorem op_swap {P f : ℕ → ℕ → ℝ} (hP : IsSymm P) (hf : IsSymm f) (a b : ℕ) :
    op P f b a = op P f a b := by
  simp only [op, src, srcLow_swap hf, hP (b + 1) (a + 1), hP b (a + 1), hP (b + 1) a, hf b a]
  ring

theorem e0_symm : IsSymm e0 := fun a b => by
  unfold e0; split_ifs <;> first | rfl | (exfalso; omega)

theorem zero_symm : IsSymm (0 : ℕ → ℕ → ℝ) := fun _ _ => rfl

theorem step_swap {f : ℕ → ℕ → ℝ} (hf : IsSymm f) (a b : ℕ) : step f b a = step f a b := by
  unfold step
  rw [lowerLin_swap hf, op_swap (fun a b => cmul_swap hf b a) zero_symm,
    op_swap (fun a b => cmul_swap e0_symm b a) e0_symm,
    show ((b : ℝ) * a + b + a - 1) = a * b + a + b - 1 by ring]

theorem trunc_symm (n : ℕ) : IsSymm (trunc n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro a b
    rw [trunc_succ, trunc_succ, add_comm b a, step_swap ih, ih]

theorem wcoef_symm : IsSymm wcoef := fun a b => by
  rw [wcoef, wcoef, add_comm b a, trunc_symm]

/-- The formal label is symmetric, hence real. -/
theorem coef_symm : IsSymm coef := fun a b => by
  rw [coef, coef, e0_symm, wcoef_symm]

/-! ### The normalization `v = x² + y² + O₃` -/

theorem coef_low :
    coef 0 0 = 0 ∧ coef 1 0 = 0 ∧ coef 0 1 = 0 ∧ coef 2 0 = 0 ∧ coef 1 1 = 1 ∧ coef 0 2 = 0 := by
  simp [coef, e0, wcoef_low]

end QS.MeridianLabel
