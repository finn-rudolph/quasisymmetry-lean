module

public import QS.Lib.CertLayout
public import QS.Lib.CertProducts
public import QS.Defs.ConicFifthValues
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Interpretation of the sparse, integer contraction in the statement's chart.
The last coordinates of a point can be chosen freely. In particular we need no
advance erasure of the upper source coefficients or the quartic oscillators. -/

@[expose] public section

namespace QS.Fifth.Arithmetic

open Cert Pressure.FifthValues QS.Products

noncomputable section

/-- Add any number of further, internal variables after the 22 statement variables. -/
def extend (r : PressureProfiles) (A ω U V : ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < 22 then point r A ω U V i else x (i-22)

variable (r : PressureProfiles) (A ω U V : ℝ) (x : ℕ → ℝ)

theorem weight_mono (m i j l : ℕ)
    (h : m < 256^5 ∧ digit m 0 = i ∧ digit m 1 = 0 ∧ digit m 2 = j ∧
      digit m 3 = 0 ∧ digit m 4 = l) :
    mono (extend r A ω U V x) m = A^i * ω^j * r.I₂^l := by
  obtain ⟨hm,h0,h1,h2,h3,h4⟩ := h
  rw [mono_eq_prod_lt _ hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, h0, h1, h2, h3, h4,
    pow_zero, one_mul, mul_one]
  rfl

abbrev DotTerms := List (CPoly × CPoly)

def dot (y : ℕ → ℝ) (ts : DotTerms) : ℝ :=
  (ts.map (fun t => eval y t.1 * eval y t.2)).sum

theorem dot_nil (y : ℕ → ℝ) : dot y [] = 0 := by simp [dot]

theorem dot_cons (y : ℕ → ℝ) (p q : CPoly) (ts : DotTerms) :
    dot y ((p,q) :: ts) = eval y p * eval y q + dot y ts := by simp [dot]

def check (ts : DotTerms) (D : ℤ) (p : CPoly) : Bool :=
  checkProducts (ts.map fun t => [t.1,t.2]) (shiftP D 0 p)

theorem check_ok (hA : A ≠ 0) (hω : ω ≠ 0) (ts : DotTerms) (D : ℤ) (p : CPoly)
    (h : check ts D p = true) (hp : below 22 p = true) :
    dot (extend r A ω U V x) ts = (D : ℝ) * value (point r A ω U V) p := by
  let y := extend r A ω U V x
  have h01 : y 0 * y 1 = 1 := mul_inv_cancel₀ hA
  have h23 : y 2 * y 3 = 1 := mul_inv_cancel₀ hω
  have e := checkProducts_sound y (ts.map fun t : CPoly × CPoly => [t.1,t.2]) (shiftP D 0 p) h h01 h23
  have h0 : ∀ t ∈ p, ∀ i, digit 0 i + digit t.2 i < 256 := by
    intro t _ i
    rw [digit_zero_left, zero_add]
    exact digit_lt _ _
  have he : eval y p = value (point r A ω U V) p :=
    eval_below y (point r A ω U V) 22 _ hp (fun i hi => by simp [y, extend, hi])
  rw [eval_shiftP y D 0 p h0, mono_zero, mul_one, he] at e
  simpa only [y, dot, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] using e

end

end QS.Fifth.Arithmetic
