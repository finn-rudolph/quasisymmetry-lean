module

public import QS.Defs.PressureProfiles
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The 39 variables of the pressure model (`QS.RowLift`, natural order;
`QS/Data/RowLiftBase.lean`) as functions of arclength, built from the abstract data of
`PressureRows` (`QS.PressureData`), and their derivatives on an open set where the data are
regular.

In the notation of `statements/PressureRows.md`, `τ = T0 + I2 - n ki²` and `D k = k (P0 - x)`.

| index | variable | function of `l` |
|---|---|---|
| 0, 1 | `k`, `ki` | `k`, `k⁻¹` |
| 2, 3 | `nu`, `ni` | `n`, `n⁻¹` |
| 4 | `x` | `x = -n σ` |
| 5 … 11 | `P0 … P6` | `D^i p_d`, `p_d = Dk/k + x` |
| 12 … 18 | `T0 … T6` | `D^i Y_c`, `Y_c = τ - I₂ + n/k²` |
| 19, 20 | `a`, `b` | pair `(1,1)`: `a₁₁`, `b₁₁` |
| 21, 22 | `c`, `d` | pair `(2,2)`: `a₂₂`, `b₂₂` |
| 23, 24 | `a3`, `c3` | cosines of the pairs `(3,1)`, `(3,3)`: `a₃₁`, `a₃₃` |
| 25 … 30 | `b20 b11 b02 c30 c21 c12` | strengths `B₂₀ B₁₁ B₀₂ B₃₀ B₂₁ B₁₂` (`b i j`) |
| 31 … 34 | `e31 e22 e13 e04` | strengths `B₃₁ B₂₂ B₁₃ B₀₄` |
| 35 … 38 | `I2 I4 pp pp2` | `I₂ I₄ pp pp2` |

All other indices are `0`. The rates are proved pointwise on `J` (`deriv_vars_*`): the two
first rows of `RatesOn` give `D k`, `D x`; `D ki` and `D k` need only `k ≠ 0`, the Riccati
rate needs `RatesOn` (or `RiccatiOn`, `ratesOn_of_riccatiOn`), the oscillators come from
`RegularOn.modes`. -/

@[expose] public section

namespace QS.PressureRowModel

open QS
open scoped ContDiff

noncomputable section

/-- The 39 variables as functions of arclength (table in the module docstring). -/
def vars (d : PressureData) : ℕ → ℝ → ℝ
  | 0 => d.k
  | 1 => fun l => (d.k l)⁻¹
  | 2 => fun _ => d.profiles.n
  | 3 => fun _ => d.profiles.n⁻¹
  | 4 => d.x
  | 5 => d.pD
  | 6 => deriv^[1] d.pD
  | 7 => deriv^[2] d.pD
  | 8 => deriv^[3] d.pD
  | 9 => deriv^[4] d.pD
  | 10 => deriv^[5] d.pD
  | 11 => deriv^[6] d.pD
  | 12 => d.Yc
  | 13 => deriv^[1] d.Yc
  | 14 => deriv^[2] d.Yc
  | 15 => deriv^[3] d.Yc
  | 16 => deriv^[4] d.Yc
  | 17 => deriv^[5] d.Yc
  | 18 => deriv^[6] d.Yc
  | 19 => d.modes.a 1 1
  | 20 => d.modes.b 1 1
  | 21 => d.modes.a 2 2
  | 22 => d.modes.b 2 2
  | 23 => d.modes.a 3 1
  | 24 => d.modes.a 3 3
  | 25 => fun _ => d.profiles.b 2 0
  | 26 => fun _ => d.profiles.b 1 1
  | 27 => fun _ => d.profiles.b 0 2
  | 28 => fun _ => d.profiles.b 3 0
  | 29 => fun _ => d.profiles.b 2 1
  | 30 => fun _ => d.profiles.b 1 2
  | 31 => fun _ => d.profiles.b 3 1
  | 32 => fun _ => d.profiles.b 2 2
  | 33 => fun _ => d.profiles.b 1 3
  | 34 => fun _ => d.profiles.b 0 4
  | 35 => fun _ => d.profiles.I₂
  | 36 => fun _ => d.profiles.I₄
  | 37 => fun _ => d.profiles.pp
  | 38 => fun _ => d.profiles.pp2
  | _ => fun _ => 0

variable {d : PressureData} {J : Set ℝ}

theorem k_ne (h : d.RegularOn J) {l : ℝ} (hl : l ∈ J) : d.k l ≠ 0 :=
  (h.positive l hl).ne'

theorem contDiffOn_iterate_deriv {f : ℝ → ℝ} (hJ : IsOpen J) (hf : ContDiffOn ℝ ∞ f J) (n : ℕ) :
    ContDiffOn ℝ ∞ (deriv^[n] f) J := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ']
    exact ih.deriv_of_isOpen hJ (by rfl)

theorem contDiffOn_x (h : d.RegularOn J) : ContDiffOn ℝ ∞ d.x J :=
  show ContDiffOn ℝ ∞ (fun l => -d.profiles.n * d.σ l) J from contDiffOn_const.mul h.tilt

theorem contDiffOn_pD (h : d.RegularOn J) : ContDiffOn ℝ ∞ d.pD J :=
  show ContDiffOn ℝ ∞ (fun l => deriv d.k l / d.k l + d.x l) J from
    ((h.curvature.deriv_of_isOpen h.isOpen (by rfl)).div h.curvature fun _ hl => k_ne h hl).add
      (contDiffOn_x h)

theorem contDiffOn_Yc (h : d.RegularOn J) : ContDiffOn ℝ ∞ d.Yc J :=
  show ContDiffOn ℝ ∞ (fun l => d.τ l - d.profiles.I₂ + d.profiles.n / d.k l ^ 2) J from
    (h.torsion.sub contDiffOn_const).add
      (contDiffOn_const.div (h.curvature.pow 2) fun _ hl => pow_ne_zero 2 (k_ne h hl))

theorem slot_one_one : TransportPairs.slot 1 1 := ⟨le_rfl, le_rfl, rfl⟩
theorem slot_two_two : TransportPairs.slot 2 2 := ⟨by norm_num, le_rfl, rfl⟩
theorem slot_three_one : TransportPairs.slot 3 1 := ⟨le_rfl, by norm_num, rfl⟩
theorem slot_three_three : TransportPairs.slot 3 3 := ⟨by norm_num, le_rfl, rfl⟩

/-- Every variable in the model is `C^∞` on `J`. -/
theorem contDiffOn_vars (h : d.RegularOn J) (i : ℕ) : ContDiffOn ℝ ∞ (vars d i) J := by
  have hP := contDiffOn_iterate_deriv h.isOpen (contDiffOn_pD h)
  have hT := contDiffOn_iterate_deriv h.isOpen (contDiffOn_Yc h)
  have m11 := h.modes 1 1 (by norm_num) slot_one_one
  have m22 := h.modes 2 2 (by norm_num) slot_two_two
  have m31 := h.modes 3 1 (by norm_num) slot_three_one
  have m33 := h.modes 3 3 (by norm_num) slot_three_three
  match i with
  | 0 => exact h.curvature
  | 1 => exact h.curvature.inv fun _ hl => k_ne h hl
  | 2 => exact contDiffOn_const
  | 3 => exact contDiffOn_const
  | 4 => exact contDiffOn_x h
  | 5 => exact contDiffOn_pD h
  | 6 => exact hP 1
  | 7 => exact hP 2
  | 8 => exact hP 3
  | 9 => exact hP 4
  | 10 => exact hP 5
  | 11 => exact hP 6
  | 12 => exact contDiffOn_Yc h
  | 13 => exact hT 1
  | 14 => exact hT 2
  | 15 => exact hT 3
  | 16 => exact hT 4
  | 17 => exact hT 5
  | 18 => exact hT 6
  | 19 => exact m11.1
  | 20 => exact m11.2.1
  | 21 => exact m22.1
  | 22 => exact m22.2.1
  | 23 => exact m31.1
  | 24 => exact m33.1
  | 25 => exact contDiffOn_const
  | 26 => exact contDiffOn_const
  | 27 => exact contDiffOn_const
  | 28 => exact contDiffOn_const
  | 29 => exact contDiffOn_const
  | 30 => exact contDiffOn_const
  | 31 => exact contDiffOn_const
  | 32 => exact contDiffOn_const
  | 33 => exact contDiffOn_const
  | 34 => exact contDiffOn_const
  | 35 => exact contDiffOn_const
  | 36 => exact contDiffOn_const
  | 37 => exact contDiffOn_const
  | 38 => exact contDiffOn_const
  | _ + 39 => exact contDiffOn_const

/-! ### Pointwise rates on `J` -/

theorem differentiableAt_k (h : d.RegularOn J) {l : ℝ} (hl : l ∈ J) : DifferentiableAt ℝ d.k l :=
  (h.curvature.differentiableOn (by simp)).differentiableAt (h.isOpen.mem_nhds hl)

/-- The first rate of `RatesOn` holds by the definition of `p_d` wherever `k ≠ 0`. -/
theorem deriv_k_eq (h : d.RegularOn J) {l : ℝ} (hl : l ∈ J) :
    deriv d.k l = d.k l * (d.pD l - d.x l) := by
  have hk := k_ne h hl
  simp only [PressureData.pD]
  field_simp
  ring

/-- `RiccatiOn` gives `RatesOn` (the two rates differ by the factor `-n/k²`). -/
theorem ratesOn_of_riccatiOn (h : d.RegularOn J) (hR : d.RiccatiOn J) : d.RatesOn J := by
  intro l hl
  refine ⟨deriv_k_eq h hl, ?_⟩
  have hk := k_ne h hl
  have hr := hR l hl
  have hx : deriv d.x l = -d.profiles.n * deriv d.σ l :=
    deriv_const_mul_field (v := d.σ) (-d.profiles.n)
  have hK : d.k l ^ 2 * (d.k l ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hk)
  rw [hx]
  simp only [PressureData.kSq, PressureData.Yc, PressureData.x] at hr ⊢
  linear_combination (-d.profiles.n * (d.k l ^ 2)⁻¹) * hr +
    (d.profiles.n * deriv d.σ l + d.profiles.n ^ 2 * (1 + d.σ l ^ 2)) * hK

theorem deriv_vars_k (h : d.RegularOn J) {l : ℝ} (hl : l ∈ J) :
    deriv (vars d 0) l = -vars d 0 l * vars d 4 l + vars d 0 l * vars d 5 l := by
  change deriv d.k l = -d.k l * d.x l + d.k l * d.pD l
  rw [deriv_k_eq h hl]
  ring

theorem deriv_vars_ki (h : d.RegularOn J) {l : ℝ} (hl : l ∈ J) :
    deriv (vars d 1) l = vars d 1 l * vars d 4 l - vars d 1 l * vars d 5 l := by
  have hk := k_ne h hl
  change deriv (fun t => (d.k t)⁻¹) l = (d.k l)⁻¹ * d.x l - (d.k l)⁻¹ * d.pD l
  rw [deriv_fun_inv'' (differentiableAt_k h hl) hk, deriv_k_eq h hl]
  field_simp
  ring

theorem deriv_vars_x (h : d.RegularOn J) (hR : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    deriv (vars d 4) l = -vars d 1 l ^ 4 * vars d 2 l ^ 2 +
      2 * vars d 1 l ^ 2 * vars d 2 l * vars d 12 l + vars d 2 l ^ 2 + vars d 4 l ^ 2 := by
  have hk := k_ne h hl
  change deriv d.x l = -(d.k l)⁻¹ ^ 4 * d.profiles.n ^ 2 +
      2 * (d.k l)⁻¹ ^ 2 * d.profiles.n * d.Yc l + d.profiles.n ^ 2 + d.x l ^ 2
  rw [(hR l hl).2]
  simp only [PressureData.kSq]
  field_simp
  ring

theorem deriv_vars_P (i : ℕ) (hi : i ≤ 5) (l : ℝ) : deriv (vars d (5 + i)) l = vars d (6 + i) l := by
  interval_cases i <;> rfl

theorem deriv_vars_T (i : ℕ) (hi : i ≤ 5) (l : ℝ) : deriv (vars d (12 + i)) l = vars d (13 + i) l := by
  interval_cases i <;> rfl

theorem deriv_vars_a (h : d.RegularOn J) {l : ℝ} (hl : l ∈ J) :
    deriv (vars d 19) l = -vars d 2 l * vars d 20 l := by
  change deriv (d.modes.a 1 1) l = -d.profiles.n * d.modes.b 1 1 l
  rw [((h.modes 1 1 (by norm_num) slot_one_one).2.2 l hl).1]
  push_cast
  ring

theorem deriv_vars_b (h : d.RegularOn J) {l : ℝ} (hl : l ∈ J) :
    deriv (vars d 20) l = vars d 2 l * vars d 19 l := by
  change deriv (d.modes.b 1 1) l = d.profiles.n * d.modes.a 1 1 l
  rw [((h.modes 1 1 (by norm_num) slot_one_one).2.2 l hl).2]
  push_cast
  ring

theorem deriv_vars_c (h : d.RegularOn J) {l : ℝ} (hl : l ∈ J) :
    deriv (vars d 21) l = -2 * vars d 2 l * vars d 22 l := by
  change deriv (d.modes.a 2 2) l = -2 * d.profiles.n * d.modes.b 2 2 l
  rw [((h.modes 2 2 (by norm_num) slot_two_two).2.2 l hl).1]
  push_cast
  ring

theorem deriv_vars_d (h : d.RegularOn J) {l : ℝ} (hl : l ∈ J) :
    deriv (vars d 22) l = 2 * vars d 2 l * vars d 21 l := by
  change deriv (d.modes.b 2 2) l = 2 * d.profiles.n * d.modes.a 2 2 l
  rw [((h.modes 2 2 (by norm_num) slot_two_two).2.2 l hl).2]
  push_cast
  ring

/-- The profile constants of the model (`QS.RowLift.consts`): indices 2, 3, 25–30, 35–37. -/
theorem deriv_vars_const (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ (25 ≤ i ∧ i ≤ 30) ∨ (35 ≤ i ∧ i ≤ 37))
    (l : ℝ) : deriv (vars d i) l = 0 := by
  rcases hi with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact deriv_const l _
  · exact deriv_const l _
  · interval_cases i <;> exact deriv_const l _
  · interval_cases i <;> exact deriv_const l _

end

end QS.PressureRowModel
