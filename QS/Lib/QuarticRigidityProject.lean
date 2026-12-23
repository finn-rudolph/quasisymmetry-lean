module

public import QS.Lib.CertUnit
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-! Splitting packed polynomials linear in one coordinate. The extraction
operator simply filters terms, so its result can be fed back into the
integer certificate checker. -/

@[expose] public section

namespace QS.Quartic.Project

open QS.Cert Polynomial

noncomputable section

def select (p : CPoly) (i j e : ℕ) : CPoly :=
  p.filter (fun t => digit t.2 i == e && digit t.2 j == 0)

def part (p : CPoly) (i j b : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  (p.map fun t => if digit t.2 j = b then
    C ((t.1 : ℝ) * mono a t.2) * X ^ digit t.2 i else 0).sum

theorem coeff_part (p : CPoly) (i j e : ℕ) (a : ℕ → ℝ) :
    (part p i j 0 a).coeff e = Cert.eval a (select p i j e) := by
  induction p with
  | nil => simp [part, select]
  | cons t p ih =>
    unfold part select at ih ⊢
    simp only [List.map_cons, List.sum_cons, coeff_add, ih, List.filter_cons]
    by_cases hj : digit t.2 j = 0 <;> by_cases hi : digit t.2 i = e <;>
      simp only [hj, ite_true, ite_false, coeff_C_mul_X_pow] <;> simp [hj, hi]
    grind

theorem mono_mark {m i j : ℕ} {a v : ℕ → ℝ} {T x : ℝ}
    (hv : ∀ u, digit m u ≠ 0 →
      v u = a u * (if u = i then T else 1) * (if u = j then x else 1)) :
    mono v m = mono a m * T ^ digit m i * x ^ digit m j := by
  let r := Finset.range (m + i + j + 1)
  have hi : i ∈ r := Finset.mem_range.mpr (by omega)
  have hj : j ∈ r := Finset.mem_range.mpr (by omega)
  have ht : T ^ digit m i = ∏ u ∈ r, (if u = i then T else 1) ^ digit m u := by
    simp_rw [ite_pow, one_pow]
    rw [Finset.prod_ite_eq', ite_eq_left hi]
  have hx : x ^ digit m j = ∏ u ∈ r, (if u = j then x else 1) ^ digit m u := by
    simp_rw [ite_pow, one_pow]
    rw [Finset.prod_ite_eq', ite_eq_left hj]
  have hm : m ≤ m + i + j + 1 := by omega
  rw [ht, hx, mono_eq_prod v hm, mono_eq_prod a hm, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => ?_
  by_cases h : digit m u = 0
  · simp [h]
  rw [hv u h, mul_pow, mul_pow]

theorem project {p : CPoly} {i j : ℕ} {a v : ℕ → ℝ} {T x : ℝ}
    (hv : ∀ t ∈ p, digit t.2 j ≤ 1 ∧
      ∀ u, digit t.2 u ≠ 0 → v u = a u * (if u = i then T else 1) * (if u = j then x else 1)) :
    Cert.eval v p = (part p i j 0 a).eval T + x * (part p i j 1 a).eval T := by
  induction p with
  | nil => simp [part]
  | cons t p ih =>
    obtain ⟨hj, h⟩ := hv t List.mem_cons_self
    rw [eval_cons, mono_mark h, ih (fun t ht => hv t (List.mem_cons_of_mem _ ht))]
    rcases (show digit t.2 j = 0 ∨ digit t.2 j = 1 by omega) with hj | hj <;>
      simp only [part, List.map_cons, List.sum_cons, hj, ite_true, ite_false,
        Nat.zero_ne_one, Nat.one_ne_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X,
        eval_zero] <;> ring

theorem replace {p : CPoly} {v w : ℕ → ℝ} {i : ℕ}
    (hv : ∀ u, u ≠ i → v u = w u) (hp : p.all (fun t => digit t.2 i == 0) = true) :
    Cert.eval v p = Cert.eval w p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hp
    rw [eval_cons, eval_cons, ih hp.2]
    have hm : mono v t.2 = mono w t.2 := by
      refine Finset.prod_congr rfl fun u _ => ?_
      by_cases h : u = i
      · simp [h, hp.1]
      rw [hv u h]
    rw [hm]

end

end QS.Quartic.Project
