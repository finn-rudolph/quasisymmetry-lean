module

public import QS.Lib.ActiveClockFieldRewrite
public import QS.Lib.PressureInputQ2
public import QS.Lib.PressureInputRow3
public import QS.Proofs.ClockTurnExample
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! The three P4 rows on the turning conic. Use the 39 variables of the pressure row model.
Both shifted functions vanish identically, so all their jets disappear.
The remaining reductions use just the profiles, the forced pair, and
x² = 8 (4/k² - 1 - 1/k⁴), n² = 8, k · k⁻¹ = 1. -/

@[expose] public section

namespace QS.ClockTurnExample

open ActiveClock Packed Cert RowLift

noncomputable section

def vanish : List ℕ := (List.range 16).map (5 + ·) ++ [23,24,26,29,37,38]

/-- Variables 21 and 22 are the actual cosine and sine coefficients.
The cosine formula uses x = -nσ. The same rules set the strengths and I₂, I₄. -/
def values : List Rule := [
  ⟨8, [3], v 2⟩,
  ⟨36, [21], neg (times (sq (v 0)) (v 4))⟩,
  ⟨36, [22], times (v 2) (plus (sq (v 0)) (const (-2)))⟩,
  ⟨36, [25], const 19⟩,
  ⟨36, [27], const 1⟩,
  ⟨27, [28], const 11⟩,
  ⟨54, [30], const 13⟩,
  ⟨6, [35], v 2⟩,
  ⟨72, [36], neg (v 2)⟩]

def energy : Rule :=
  ⟨1, [4,4], plus (times (const 32) (sq (v 1)))
    (times (const (-8)) (plus (const 1) (sq (sq (v 1)))))⟩

def frequency : Rule := ⟨1, [2,2], const 8⟩
def inverse : Rule := ⟨1, [0,1], const 1⟩

/-- Each pass preserves the value even if a factor remains. The final
test requires the entire polynomial to vanish. -/
def rules : List Rule :=
  vanish.map (fun i => ⟨1, [i], raw []⟩) ++
  values.flatMap (List.replicate 4) ++
  List.replicate 2 energy ++ List.replicate 3 frequency ++ List.replicate 8 inverse

/-- Every denominator in `values` divides 216. Supply enough factors
for products in the jets. Only nonvanishing of this scale is required. -/
def scale : ℤ := 216 ^ 8

def zeroRow (p : CPoly) : Bool :=
  check ((times (const scale) (raw p)).rewriteAll rules) (raw [])

theorem rows : [jet_Q2_0, jet_C32_0, jet_Q3_0].all zeroRow = true := by decide +kernel

open PressureRowModel

private def env (l : ℝ) (i : ℕ) := vars d i l

private theorem shifts : d.pD = (fun _ => 0) ∧ d.Yc = (fun _ => 0) := by
  constructor <;> funext l <;> have h := zero_norm l <;> unfold PressureData.Gc at h <;> nlinarith

private theorem vanish_ok (l : ℝ) (i : ℕ) (hi : i ∈ vanish) : env l i = 0 := by
  have hd : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by funext t; simp
  rcases List.mem_append.mp hi with h | h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have hj' := List.mem_range.mp hj
    interval_cases j <;> first | rfl |
      norm_num [env, vars, shifts.1, shifts.2, hd, Function.iterate_fixed hd]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem cosine (l : ℝ) : 36 * d.modes.a 2 2 l = -(d.k l ^ 2 * d.x l) := by
  have hp := congrFun shifts.1 l
  change deriv d.k l / d.k l + d.x l = 0 at hp
  have hk := (regular.positive l (Set.mem_univ _)).ne'
  have hn := negative.ne
  change 36 * (-(n/36) * (-(d.k l * deriv d.k l) / n)) = _
  field_simp at hp ⊢
  linear_combination hp

private theorem sine (l : ℝ) : 36 * d.modes.b 2 2 l = n * (d.k l ^ 2 - 2) := by
  change 36 * (n/36 * (d.k l ^ 2 - 2)) = _
  ring

/-- Eliminate both phases from the amplitude, using the same two
identities as the row substitution. -/
private theorem energy_eq (l : ℝ) :
    d.x l ^ 2 = 32 * (d.k l)⁻¹ ^ 2 - 8 * (1 + ((d.k l)⁻¹ ^ 2) ^ 2) := by
  have h : (36 * d.modes.a 2 2 l)^2 + (36 * d.modes.b 2 2 l)^2 = 24 := by
    rw [mul_pow, mul_pow, ← mul_add, amplitude]
    norm_num
  rw [cosine, sine, neg_sq, mul_pow, mul_pow, square] at h
  have hk := (regular.positive l (Set.mem_univ _)).ne'
  field_simp
  linear_combination h

private theorem values_ok (l : ℝ) (r : Rule) (hr : r ∈ values) : r.Holds (env l) := by
  let y := env l
  simp only [values, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Rule.Holds, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  · convert var y 2 using 1
    change (↑(8 : ℤ) : ℝ) * n⁻¹ = n
    push_cast
    rw [← square, pow_two, mul_inv_cancel_right₀ negative.ne]
  · convert ((var y 0).square.mul (var y 4)).neg using 1
    push_cast
    exact cosine l
  · convert (var y 2).mul ((var y 0).square.add (num y (-2))) using 1
    push_cast
    exact sine l
  · convert num y 19 using 1
    change (↑(36 : ℤ) : ℝ) * (19 / 36) = _
    norm_num
  · convert num y 1 using 1
    change (↑(36 : ℤ) : ℝ) * (1 / 36) = _
    norm_num
  · convert num y 11 using 1
    change (↑(27 : ℤ) : ℝ) * (11 / 27) = _
    norm_num
  · convert num y 13 using 1
    change (↑(54 : ℤ) : ℝ) * (13 / 54) = _
    norm_num
  · convert var y 2 using 1
    change (↑(6 : ℤ) : ℝ) * (n/6) = n
    push_cast
    ring
  · convert (var y 2).neg using 1
    change (↑(72 : ℤ) : ℝ) * (-n/72) = -n
    push_cast
    ring

private theorem rules_ok (l : ℝ) (r : Rule) (hr : r ∈ rules) : r.Holds (env l) := by
  simp only [rules, List.mem_append, List.mem_flatMap, List.mem_replicate] at hr
  rcases hr with (((ha | ⟨p,hp,_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    simp [Rule.Holds, Gives, Packed.val, raw, vanish_ok l i hi]
  · exact values_ok l _ hp
  · let y := env l
    have h := ((num y 32).mul (var y 1).square).add
      ((num y (-8)).mul ((num y 1).add (var y 1).square.square))
    simp only [energy, Rule.Holds, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Int.cast_one, one_mul, mul_one, ← pow_two]
    convert h using 1
    push_cast
    rw [neg_mul, ← sub_eq_add_neg]
    exact energy_eq l
  · simp only [frequency, Rule.Holds, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Int.cast_one, one_mul, mul_one, ← pow_two]
    convert num (env l) 8 using 1
    push_cast
    exact square
  · simp only [inverse, Rule.Holds, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Int.cast_one, one_mul, mul_one]
    convert num (env l) 1 using 1
    push_cast
    exact mul_inv_cancel₀ (regular.positive l (Set.mem_univ _)).ne'

private theorem zeroRow_sound (l : ℝ) {p : CPoly} (hp : zeroRow p = true) :
    inputValue d p l = 0 := by
  have h : Gives (env l) (raw p) (inputValue d p l) := fun _ => rfl
  have hz : Gives (env l) (raw []) 0 := fun _ => rfl
  have he := (((num (env l) scale).mul h).rewriteAll (rules_ok l)).checked hz hp
  exact (mul_eq_zero.mp he).resolve_left (by norm_num [scale])

/-- The lemmas in `PressureInput` identify the three checked polynomials with 3 Q₂, 24 C₃₂
and 12 Q₃ on the regular data with zero shear and B₀₃ = 0. -/
theorem p4 : Pressure.P4 d Set.univ := by
  have hR := ratesOn_of_riccatiOn regular riccati
  have hP : PilotRegime d := ⟨rfl,rfl,rfl⟩
  have h := rows
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at h
  refine ⟨riccati, fun l hl => ?_⟩
  have hq := zeroRow_sound l h.1
  have hc := zeroRow_sound l h.2.1
  have ht := zeroRow_sound l h.2.2
  rw [PressureInput.q2_input regular hR hP l hl] at hq
  rw [PressureInput.c32_input regular hR hP l hl] at hc
  rw [PressureInput.q3_input regular hR hP l hl] at ht
  exact ⟨by linarith, by linarith, by linarith⟩

end
end QS.ClockTurnExample
