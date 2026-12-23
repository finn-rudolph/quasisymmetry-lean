module

public import QS.Proofs.PlaceAffineReplace
public import QS.Lib.ParticularPlaceLimits
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Separating Laurent coefficients in the two affine tests. After reducing Z², each term of
degree d is kᵈ (Z/k)^(d mod 2) times a scalar. At the pole Z/k is a unit. Thus distinct
degrees cannot cancel, including when the place is ramified. -/

@[expose] public section

namespace QS.PressurePlace.Affine

open Cert
open scoped LaurentSeries WithZero

noncomputable section

def point {F : IntermediateField ℂ ℂ⸨X⸩} (k Z : F) (u : ℕ → ℂ) : ℕ → F
  | 0 => k
  | 1 => k⁻¹
  | 4 => Z
  | i => algebraMap ℂ F (u i)

def fixed (u : ℕ → ℂ) : ℕ → ℂ
  | 0 | 1 | 4 => 1
  | i => u i

def degree (m : ℕ) : ℤ := (digit m 0 : ℤ) - digit m 1 + digit m 4

def parity (d : ℤ) : ℕ := (d % 2).toNat

def reduced (p : CPoly) : Bool :=
  p.all fun t => decide (digit t.2 4 = parity (degree t.2))

def terms (d : ℤ) (p : CPoly) := p.filter fun t => decide (degree t.2 = d)

def coeff (p : Poly) (d : ℤ) : Poly :=
  ⟨terms d p.tab, p.ok && reduced p.tab⟩

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k Z : F} {v : Valuation F ℤᵐ⁰}
  {p : CPoly} {u : ℕ → ℂ} {d : ℤ}

private theorem factor (a : F) (m j : ℕ) :
    mono (fun i => if i = j then a else 1) m = a ^ digit m j := by
  rw [mono_eq_prod _ (le_max_left m (j + 1)), Finset.prod_eq_single_of_mem j
    (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right m (j + 1))))]
  · simp
  intro i _ hi
  simp [hi]

private theorem mono_point (u : ℕ → ℂ) (hk : k ≠ 0) (Z : F) (m : ℕ)
    (hr : digit m 4 = parity (degree m)) :
    mono (point k Z u) m = k ^ degree m * (Z / k) ^ parity (degree m) *
      algebraMap ℂ F (mono (fixed u) m) := by
  have he : point k Z u = fun i =>
      (if i = 0 then k else 1) * (if i = 1 then k⁻¹ else 1) *
      (if i = 4 then Z else 1) * algebraMap ℂ F (fixed u i) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [point, fixed]
  rw [he, Face.mono_mul, Face.mono_mul, Face.mono_mul, factor, factor, factor, ← hr]
  congr 1
  · rw [degree, zpow_add₀ hk, zpow_sub₀ hk, zpow_natCast, zpow_natCast, zpow_natCast,
      div_pow, inv_pow, mul_assoc (_ / _), mul_div_cancel₀ _ (pow_ne_zero _ hk)]
    ring
  simp only [mono, map_prod, map_pow]

private theorem split_point (hk : k ≠ 0) (Z : F) (u : ℕ → ℂ) (d : ℤ)
    (hr : reduced p = true) :
    eval (point k Z u) p =
      k ^ d * (Z / k) ^ parity d * algebraMap ℂ F (eval (fixed u) (terms d p)) +
      eval (point k Z u) (p.filter fun t => !decide (degree t.2 = d)) := by
  induction p with
  | nil => simp [terms]
  | cons t p ih =>
    simp only [reduced, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
    rw [eval_cons, ih hr.2, List.filter_cons]
    by_cases h : degree t.2 = d
    · rw [mono_point u hk Z _ hr.1, h]
      simp only [terms, List.filter_cons, h, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, eval_cons, map_add, map_mul, map_intCast]
      ring
    simp [terms, h, add_left_comm]

private theorem lower (hv : IsPlace v) (hk : 1 < v k) (hz : v (Z / k) = 1)
    (u : ℕ → ℂ) (hr : reduced p = true) (hd : ∀ t ∈ p, degree t.2 < d) :
    v (eval (point k Z u) p) < v k ^ d := by
  have hp := zero_lt_one.trans hk
  induction p with
  | nil => simpa using zpow_pos hp d
  | cons t p ih =>
    simp only [reduced, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
    rw [eval_cons]
    apply v.map_add_lt _ (ih hr.2 (fun t ht => hd t (List.mem_cons_of_mem _ ht)))
    rw [mono_point u (v.ne_zero_iff.mp (zero_lt_one.trans hk).ne') Z _ hr.1, ← map_intCast (algebraMap ℂ F),
      map_mul, map_mul, map_mul, map_pow, hz, one_pow, mul_one, map_zpow₀]
    exact ((mul_le_of_le_one_left zero_le (hv.const_le _)).trans
      (mul_le_of_le_one_right zero_le (hv.const_le _))).trans_lt
        (zpow_lt_zpow_right₀ hk (hd t List.mem_cons_self))

private theorem remove (hv : IsPlace v) (hk : 1 < v k) (hz : v (Z / k) = 1)
    (hr : reduced p = true) (hd : ∀ t ∈ p, degree t.2 ≤ d)
    (he : eval (point k Z u) p = 0) :
    eval (fixed u) (terms d p) = 0 ∧
      eval (point k Z u) (p.filter fun t => !decide (degree t.2 = d)) = 0 := by
  rw [split_point (v.ne_zero_iff.mp (zero_lt_one.trans hk).ne') Z u d hr] at he
  have ht : eval (fixed u) (terms d p) = 0 := by
    by_contra ht
    have hl := lower (p := p.filter fun t => !decide (degree t.2 = d)) (d := d) hv hk hz u
      (List.all_eq_true.mpr (fun t h =>
        List.all_eq_true.mp hr t (List.mem_filter.mp h).1)) (by
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
          exact fun t h => lt_of_le_of_ne (hd t h.1) h.2)
    rw [eq_neg_of_add_eq_zero_right he, v.map_neg, map_mul, map_mul, map_pow,
      map_zpow₀, hz, one_pow, hv.const_eq ht, mul_one, mul_one] at hl
    exact lt_irrefl _ hl
  exact ⟨ht, by simpa [ht] using he⟩

private theorem all_coeff (hv : IsPlace v) (hk : 1 < v k) (hz : v (Z / k) = 1)
    (hr : reduced p = true) (he : eval (point k Z u) p = 0) (d : ℤ) (n : ℕ)
    (hd : ∀ t ∈ p, degree t.2 ≤ d + n) : eval (fixed u) (terms d p) = 0 := by
  induction n generalizing p with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hd
    exact (remove hv hk hz hr hd he).1
  | succ n ih =>
    have h := (remove hv hk hz hr hd he).2
    have h' := ih (List.all_eq_true.mpr (fun t ht =>
      List.all_eq_true.mp hr t (List.mem_filter.mp ht).1)) h (by
        intro t ht
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ht
        have := hd t ht.1
        omega)
    rw [terms, List.filter_filter] at h'
    have hfun : (fun t : ℤ × ℕ => decide (degree t.2 = d) &&
        !decide (degree t.2 = d + (↑(n + 1 : ℕ) : ℤ))) = fun t => decide (degree t.2 = d) := by
      funext t
      by_cases ht : degree t.2 = d <;> simp [ht]; omega
    simpa only [terms, hfun] using h'

theorem Poly.Represents.coeff {P : Poly}
    (h : P.Represents (point k Z u) 0) (hv : IsPlace v) (hk : 1 < v k)
    (hz : v (Z / k) = 1) (d : ℤ) : (Affine.coeff P d).Represents (fixed u) 0 := by
  intro hs
  obtain ⟨ho, hr⟩ := Bool.and_eq_true _ _ |>.mp hs
  exact all_coeff hv hk hz hr (h ho) d (510 + d.natAbs) (fun t _ => by
    unfold degree
    have := digit_lt t.2 0
    have := digit_lt t.2 4
    omega)

end

end QS.PressurePlace.Affine
