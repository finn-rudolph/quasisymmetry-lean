module

public import QS.Lib.ClockDiskInputWeight
public import QS.Lib.CertSum
public import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-! Scale a raw disk row without any negative exponents in its new
order variable. Both charts use H = k⁻¹. Bounded spin uses h = H²
and admits a common factor of h, with free axial jets. This is the
extra power needed for the third-order tests. The estimates below
also locate terms involving the normalized second and cubic pairs. -/

@[expose] public section

namespace QS.PressurePlace.DiskWeight

open Cert

noncomputable section

/-- Powers of H to attach to the spin jets and each wave.
The respective powers for k and its inverse are always 1 and −1. -/
structure Powers where
  y : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  f : ℕ

def bounded : Powers := ⟨0, 2, 2, 2, 4, 8⟩
def divergent : Powers := ⟨1, 2, 3, 4, 4, 8⟩

def grade (w : Powers) (i : ℕ) :=
  (if i = 0 then 1 else 0) +
  (if i = 12 then w.y else 0) + (if i = 13 then w.y else 0) +
  (if i = 14 then w.y else 0) + (if i = 15 then w.y else 0) +
  (if i = 16 then w.y else 0) + (if i = 17 then w.y else 0) +
  (if i = 18 then w.y else 0) + (if i = 43 then w.y else 0) +
  (if i = 49 then w.y else 0) + (if i = 51 then w.y else 0) +
  (if i = 53 then w.y else 0) +
  (if i = 19 then w.a else 0) + (if i = 20 then w.a else 0) +
  (if i = 21 then w.b else 0) + (if i = 22 then w.b else 0) +
  (if i = 23 then w.c else 0) + (if i = 40 then w.c else 0) +
  (if i = 24 then w.e else 0) + (if i = 41 then w.e else 0) +
  (if i = 61 then w.f else 0) + (if i = 62 then w.f else 0) +
  (if i = 63 then w.f else 0) + (if i = 64 then w.f else 0)

def mass (w : Powers) (q : ℕ) :=
  digit q 0 + w.y * spin q + w.a * first q + w.b * second q + w.c * thirdOne q +
    w.e * thirdThree q + w.f * fourth q

theorem sum_grade (w : Powers) (q : ℕ) {n : ℕ} (hn : 65 ≤ n) :
    (∑ i ∈ Finset.range n, grade w i * digit q i) = mass w q := by
  simp only [grade, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range]
  simp (disch := omega) only [ite_eq_left, one_mul]
  unfold mass spin first second thirdOne thirdThree fourth
  ring

def gap (m q : ℕ) := (2 * (m - 1) + digit q 1 - mass bounded q) / 2
def gapD (m q : ℕ) := 2 * (m - 1) + digit q 1 - mass divergent q

variable {m : ℕ} {p : CPoly} {t : ℤ × ℕ}

theorem bounded_order (h : check m p = true) (ht : t ∈ p) :
    2 * gap m t.2 + mass bounded t.2 = 2 * (m - 1) + digit t.2 1 ∧
    second t.2 + 2 * thirdOne t.2 + thirdThree t.2 ≤ gap m t.2 := by
  obtain ⟨hw, hp⟩ := weight h ht
  unfold total at hw
  simp only [gap, mass, bounded]
  omega

theorem divergent_order (h : check m p = true) (ht : t ∈ p) :
    gapD m t.2 + mass divergent t.2 = 2 * (m - 1) + digit t.2 1 ∧
    second t.2 + 2 * (thirdOne t.2 + thirdThree t.2) ≤ gapD m t.2 := by
  have hw := (weight h ht).1
  unfold total at hw
  simp only [gapD, mass, divergent]
  omega

variable {K : Type*} [Field K]

def scaled (w : Powers) (H : K) (x : ℕ → K) (i : ℕ) :=
  H ^ grade w i * (if i = 1 then H⁻¹ else 1) * x i

theorem mono_scaled (w : Powers) (H : K) (x : ℕ → K) (q : ℕ) :
    mono (scaled w H x) q = H ^ mass w q * (H⁻¹) ^ digit q 1 * mono x q := by
  rw [mono_eq_prod _ (le_max_right 65 q), mono_eq_prod _ (le_max_right 65 q),
    ← sum_grade w q (le_max_left 65 q)]
  have h1 : 1 < max 65 q := by omega
  simp only [scaled, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ite_pow, one_pow, Finset.prod_ite_eq', Finset.mem_range, ite_eq_left h1]

theorem term_eq (w : Powers) {H : K} (hH : H ≠ 0) (x : ℕ → K) (q d r : ℕ)
    (he : r + mass w q = d + digit q 1) :
    H ^ d * mono x q = H ^ r * mono (scaled w H x) q := by
  rw [mono_scaled, ← mul_assoc, ← mul_assoc, ← pow_add, he, pow_add, mul_assoc (H ^ d),
    inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hH), mul_one]

/-- Polynomial in the chart variable, with the scaled inputs left free. -/
def series (z : K) (r : ℕ → ℕ) (x : ℕ → K) (p : CPoly) : K :=
  (p.map fun t => (t.1 : K) * (z ^ r t.2 * mono x t.2)).sum

theorem row_eq (d z : K) (r : ℕ → ℕ) (x y : ℕ → K)
    (he : ∀ t ∈ p, d * mono x t.2 = z ^ r t.2 * mono y t.2) :
    d * eval x p = series z r y p := by
  induction p with
  | nil => simp [eval, series]
  | cons t p ih =>
    have ht := he t List.mem_cons_self
    specialize ih fun u hu => he u (List.mem_cons_of_mem _ hu)
    simp only [eval, series, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ih, mul_left_comm d, ht]

/-- After dividing by h, two more powers of h suffice to reach order
three in the bounded chart. The first pair may be present. -/
theorem scale_bounded (hm : 1 ≤ m) (h : check m p = true)
    {H : K} (hH : H ≠ 0) (x : ℕ → K) :
    (H ^ 2) ^ m * eval x p =
      H ^ 2 * series (H ^ 2) (gap m) (scaled bounded H x) p := by
  have hr : H ^ (2 * (m - 1)) * eval x p =
      series (H ^ 2) (gap m) (scaled bounded H x) p := by
    refine row_eq _ _ _ _ _ fun t ht => ?_
    rw [← pow_mul]
    exact term_eq bounded hH x t.2 _ _ (bounded_order h ht).1
  rw [← hr, ← mul_assoc, ← pow_add, ← pow_mul, show 2 + 2 * (m - 1) = 2 * m by omega]

theorem scale_divergent (h : check m p = true) {H : K} (hH : H ≠ 0) (x : ℕ → K) :
    H ^ (2 * (m - 1)) * eval x p =
      series H (gapD m) (scaled divergent H x) p :=
  row_eq _ _ _ _ _ fun t ht => term_eq divergent hH x t.2 _ _ (divergent_order h ht).1

end

end QS.PressurePlace.DiskWeight
