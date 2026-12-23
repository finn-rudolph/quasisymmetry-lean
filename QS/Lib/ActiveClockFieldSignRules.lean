module

public import QS.Lib.ActiveClockFieldRewrite
public import QS.Lib.ActiveClockFieldResidue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Monomial identities of the signed radial chart. Extra scalar slots
49 to 52 are the chosen unit J, the parameter, and the two corrections. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Packed Cert RowLift

noncomputable section

variable {R : Type*} [CommRing R] {x : ℕ → R} {e j : R}

def extend (x : ℕ → R) (j t w s : R) (i : ℕ) : R :=
  if i = 49 then j else if i = 50 then t else if i = 51 then w else if i = 52 then s else x i

omit [CommRing R] in
theorem extend_eq (x : ℕ → R) (j t w s : R) (i : ℕ) (hi : i ∈ allowed) :
    extend x j t w s i = x i := by
  have hh : ∀ k ∈ allowed, k ≠ 49 ∧ k ≠ 50 ∧ k ≠ 51 ∧ k ≠ 52 := by decide +kernel
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hh i hi
  rw [extend, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄]

theorem Layers.extend_vars {q : Packed} {n : ℕ} {a : R}
    (h : Layers x e q n a) (hl : limit q (n+1) = true) (j t w s : R) :
    Layers (extend x j t w s) e q n a := by
  have he (m : ℕ) : val (extend x j t w s) (piece q m) = val x (piece q m) := by
    unfold val eval
    congr 1
    refine List.map_congr_left fun b hb => ?_
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : digit b.2 i = 0
    · rw [hi, pow_zero, pow_zero]
    have hh : uses q allowed = true := (Bool.and_eq_true_iff.mp hl).1
    rw [extend_eq _ _ _ _ _ i (suppOk_spec hh i (term_support (p := q) (List.mem_filter.mp hb).1 hi))]
  unfold Layers
  rw [he, he]
  exact h

theorem Chart.extend_vars (h : Chart x e) (j t w s : R) : Chart (extend x j t w s) e :=
  ⟨h.a, h.k, h.n, h.g, h.l.extend_vars polar_limits.1 j t w s,
    h.b.extend_vars polar_limits.2 j t w s, h.dl.extend_vars flow_support.2.2.2.1 j t w s,
    h.db.extend_vars DB_check.2.1 j t w s, h.ddl.extend_vars DDL_check.2.1 j t w s,
    h.m.extend_vars principal_check.1 j t w s, h.v.extend_vars prolonged_check.2.1 j t w s⟩

def J := v 49
def T := v 50
def W₁ := v 51
def S₁ := v 52
def N := times (v 2) (sq (v 1))
def U := plus (v 5) (times J (v 12))
def F := prod [const 48, sq (v 1), G]

def rJ : Rule := ⟨1, [49,49], const (-1)⟩
def rT : Rule := ⟨1, [50,50], raw []⟩
def rK : Rule := ⟨1, [0,1], const 1⟩
def rN : Rule := ⟨1, [2,3], const 1⟩
def rG : Rule := ⟨24, [43,5,5], plus (const 1) (neg (prod [const 24,Z,sq (v 12)]))⟩

def valid := [rJ, rT, rK, rN, rG]

theorem rules_valid (h : Chart x e) (hj : x 49 ^ 2 = -1) (ht : x 50 ^ 2 = 0) :
    ∀ r ∈ valid, Rule.Holds r x := by
  intro r hr
  simp only [valid, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · change Gives x (const (-1)) ((↑(1 : ℤ))*(x 49*(x 49*1)))
    rw [Int.cast_one, one_mul, mul_one, ← pow_two, hj]
    simpa using num x (-1)
  · change Gives x (raw []) ((↑(1 : ℤ))*(x 50*(x 50*1)))
    rw [Int.cast_one, one_mul, mul_one, ← pow_two, ht]
    exact fun _ => eval_nil x
  · change Gives x (const 1) ((↑(1 : ℤ))*(x 0*(x 1*1)))
    rw [Int.cast_one, one_mul, mul_one, h.k]
    simpa using num x 1
  · change Gives x (const 1) ((↑(1 : ℤ))*(x 2*(x 3*1)))
    rw [Int.cast_one, one_mul, mul_one, h.n]
    simpa using num x 1
  · change Gives x _ ((↑(24 : ℤ))*(x 43*(x 5*(x 5*1))))
    have hh := (num x 1).add ((num x 24).mul ((var x 43).mul (var x 12).square)).neg
    convert hh using 1
    · rfl
    push_cast
    linear_combination h.g

theorem G_value (x : ℕ → R) : Gives x G (x 5 ^ 2 + x 12 ^ 2) :=
  (var x 5).square.add (var x 12).square

theorem F_value (x : ℕ → R) : Gives x F (48 * (x 1 ^ 2 * (x 5 ^ 2 + x 12 ^ 2))) := by
  simpa only [Int.cast_ofNat] using! (num x 48).mul ((var x 1).square.mul (G_value x))

theorem N_value (x : ℕ → R) : Gives x N (x 2 * x 1 ^ 2) := (var x 2).mul (var x 1).square

theorem U_value (x : ℕ → R) : Gives x U (x 5 + x 49 * x 12) :=
  (var x 5).add ((var x 49).mul (var x 12))

end

end QS.ActiveClock.Polar
