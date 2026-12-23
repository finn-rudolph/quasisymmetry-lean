module

public import QS.Lib.QuarticRigidityProject
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Weighted leading terms for the fixed-curvature elimination. The two formal
indeterminates are x and T. Specialize along x = Z² and T = Z.
At no point is the arc required to contain large values of x. -/

@[expose] public section

namespace QS.Quartic.Face

open QS.Cert
open scoped Polynomial

noncomputable section

abbrev Bi := MvPolynomial (Fin 2) ℝ

def atPoint (x T : ℝ) : Bi →+* ℝ := MvPolynomial.eval (fun i => if i = 0 then x else T)

def diag : Bi →+* ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X ^ 2 else Polynomial.X)

def Lead (p : Bi) (n : ℕ) (c : ℝ) : Prop :=
  (diag p).natDegree ≤ n ∧ (diag p).coeff n = c

variable {p q : Bi} {n m : ℕ} {a b : ℝ}

theorem Lead.add (hp : Lead p n a) (hq : Lead q n b) : Lead (p + q) n (a + b) := by
  rw [Lead, map_add, Polynomial.coeff_add, hp.2, hq.2]
  exact ⟨Polynomial.natDegree_add_le_of_degree_le hp.1 hq.1, rfl⟩

theorem Lead.sub (hp : Lead p n a) (hq : Lead q n b) : Lead (p - q) n (a - b) := by
  rw [Lead, map_sub, Polynomial.coeff_sub, hp.2, hq.2]
  exact ⟨(Polynomial.natDegree_sub_le_of_le hp.1 hq.1).trans (max_le le_rfl le_rfl), rfl⟩

theorem Lead.mul (hp : Lead p n a) (hq : Lead q m b) : Lead (p * q) (n + m) (a * b) := by
  rw [Lead, map_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]
  exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), rfl⟩

theorem Lead.ne_zero (hp : Lead p n a) (ha : a ≠ 0) : p ≠ 0 := by
  rintro rfl
  simp [Lead, ha.symm] at hp

def layer (r : CPoly) (v : ℕ → ℝ) (i : ℕ) : Bi :=
  (r.map fun t => if digit t.2 5 = i then MvPolynomial.C ((t.1 : ℝ) * mono v t.2) *
    MvPolynomial.X 0 ^ digit t.2 6 * MvPolynomial.X 1 ^ digit t.2 4 else 0).sum

def weight (m : ℕ) : ℕ := 2 * digit m 6 + digit m 4

def leading (r : CPoly) (n i : ℕ) : CPoly :=
  r.filter (fun t => digit t.2 5 == i && weight t.2 == n)

def bounded (r : CPoly) (N D : ℕ) : Bool :=
  r.all fun t => decide (digit t.2 5 ≤ D ∧ weight t.2 + 3 * digit t.2 5 ≤ N ∧
    digit t.2 7 = 0 ∧ digit t.2 8 = 0 ∧ digit t.2 9 = 0 ∧ digit t.2 10 = 0 ∧ digit t.2 11 = 0)

theorem lead_single (m : ℕ) (c : ℝ) (h : weight m ≤ n) :
    Lead (MvPolynomial.C c * MvPolynomial.X 0 ^ digit m 6 * MvPolynomial.X 1 ^ digit m 4)
      n (if weight m = n then c else 0) := by
  simp only [Lead, diag, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, ← pow_mul, mul_assoc,
    ← pow_add, weight, Polynomial.coeff_C_mul_X_pow]
  exact ⟨(Polynomial.natDegree_C_mul_X_pow_le c _).trans h, by grind [weight]⟩

theorem lead_layer {r : CPoly} {N D : ℕ} (hb : bounded r N D = true) (v : ℕ → ℝ)
    (i : ℕ) : Lead (layer r v i) (N - 3*i) (eval v (leading r (N - 3*i) i)) := by
  induction r with
  | nil => simp [layer, leading, Lead]
  | cons t r ih =>
    simp only [bounded, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hh := ih hb.2
    unfold layer leading at hh ⊢
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hi : digit t.2 5 = i
    · have hs := lead_single (n := N - 3*i) t.2 ((t.1 : ℝ) * mono v t.2) (by omega)
      by_cases he : weight t.2 = N - 3*i
      · simpa only [hi, he, beq_self_eq_true, Bool.and_self, ite_true, eval_cons] using hs.add hh
      · simpa only [hi, he, beq_self_eq_true, Bool.true_and, beq_iff_eq, ite_true, ite_false, zero_add] using hs.add hh
    · simpa only [hi, ite_false, beq_iff_eq, Bool.and_eq_true, false_and, zero_add] using hh

def read (r : CPoly) (v : ℕ → ℝ) (x T U : ℝ) : ℝ :=
  atPoint x T (layer r v 0) + atPoint x T (layer r v 1) * U +
  atPoint x T (layer r v 2) * U ^ 2 + atPoint x T (layer r v 3) * U ^ 3 +
  atPoint x T (layer r v 4) * U ^ 4

theorem eval_read {r : CPoly} {N D : ℕ} (hb : bounded r N D = true) (hD : D ≤ 4)
    {v w : ℕ → ℝ} {x T U : ℝ}
    (hw : ∀ t ∈ r, mono w t.2 = mono v t.2 * U ^ digit t.2 5 * T ^ digit t.2 4 * x ^ digit t.2 6) :
    eval w r = read r v x T U := by
  induction r with
  | nil => simp [read, layer]
  | cons t r ih =>
    simp only [bounded, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    rw [eval_cons, hw t List.mem_cons_self, ih hb.2 (fun t ht => hw t (List.mem_cons_of_mem _ ht))]
    have h := hb.1.1.trans hD
    simp only [read, layer, List.map_cons, List.sum_cons, map_add]
    interval_cases he : digit t.2 5 <;>
      norm_num [atPoint] <;> ring

theorem layer_big {r : CPoly} {N D i : ℕ} (hb : bounded r N D = true) (hi : D < i) (v : ℕ → ℝ) :
    layer r v i = 0 := by
  simp only [bounded, List.all_eq_true, decide_eq_true_eq] at hb
  unfold layer
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  rw [ite_eq_right (ne_of_lt ((hb t ht).1.trans_lt hi))]

end

end QS.Quartic.Face
