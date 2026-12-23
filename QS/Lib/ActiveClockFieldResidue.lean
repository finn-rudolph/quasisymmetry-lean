module

public import QS.Lib.ActiveClockFieldRadial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Reduction of the polar chart at e and determination of the sign. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open RowLift Cert Packed PressureRowModel

variable {R : Type*} [CommRing R] {x : ℕ → R} {e j : R} {D : Derivation ℤ R R}

/-- A choice of imaginary unit at the special fibre. -/
structure Signed (x : ℕ → R) (j : R) : Prop extends Chart x 0 where
  sq : j ^ 2 = -1
  s : x 42 = 2 * j

theorem unit_sqrt (hj : j ^ 2 = -1) : IsUnit j := by
  exact isUnit_iff_exists_inv.mpr ⟨-j, by rw [mul_neg, ← pow_two, hj, neg_neg]⟩

theorem Chart.unit_k (h : Chart x e) : IsUnit (x 1) :=
  isUnit_iff_exists_inv'.mpr ⟨_, h.k⟩

theorem Chart.unit_n (h : Chart x e) : IsUnit (x 2) :=
  isUnit_iff_exists_inv.mpr ⟨_, h.n⟩

theorem Chart.unit_g (h : Chart x e) : IsUnit (x 5 ^ 2 + x 12 ^ 2) :=
  isUnit_iff_exists_inv'.mpr ⟨_, h.g⟩

theorem Chart.unit_B (h : Chart x e) (hj : j ^ 2 = -1) : IsUnit (x 5 + j * x 12) := by
  have he : (x 5 + j * x 12) * (x 5 - j * x 12) = x 5 ^ 2 + x 12 ^ 2 := by
    linear_combination -(x 12 ^ 2) * hj
  exact isUnit_of_mul_isUnit_left (he.symm ▸ h.unit_g :
    IsUnit ((x 5 + j * x 12) * (x 5 - j * x 12)))

theorem map_val {S : Type*} [CommRing S] (f : R →+* S) (x : ℕ → R) (q : Packed) :
    f (val x q) = val (fun i => f (x i)) q := map_eval f x _

theorem Layers.map {q : Packed} {n : ℕ} {a : R}
    (h : Layers x e q n a) {S : Type*} [CommRing S] (f : R →+* S) :
    Layers (fun i => f (x i)) (f e) q n (f a) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨f b, ?_⟩
  rw [hb, map_add, map_add, map_mul, map_mul, map_pow, map_val, map_val]

theorem Layers.leading {q : Packed} {n : ℕ} {a : R} (h : Layers x 0 q n a) :
    val x (piece q (n+1)) = a := by
  obtain ⟨b, hb⟩ := h
  simpa using hb.symm

theorem Chart.map {S : Type*} [CommRing S] (h : Chart x e) (f : R →+* S) :
    Chart (fun i => f (x i)) (f e) := by
  refine ⟨by rw [h.a, map_one], ?_, ?_, ?_, h.l.map f, h.b.map f, h.dl.map f,
    h.db.map f, h.ddl.map f, ?_, ?_⟩
  · rw [← map_mul, h.k, map_one]
  · rw [← map_mul, h.n, map_one]
  · simpa only [map_mul, map_ofNat, map_pow, map_add, map_one] using congrArg f h.g
  · simpa only [map_zero] using h.m.map f
  · simpa only [map_zero] using h.v.map f

def residue (e : R) (x : ℕ → R) : ℕ → Reduction e := fun i => reduce e (x i)

theorem Chart.reduce (h : Chart x e) : Chart (residue e x) 0 := by
  have hh := h.map (ActiveClock.reduce e)
  rw [reduce_self] at hh
  exact hh

theorem Chart.norm_eq (h : Chart x 0) (hu : IsUnit (48 : R)) : 4 + x 42 ^ 2 = 0 := by
  have hg := (var x 5).square.add (var x 12).square
  have h₄ := ((num x 4).mul (var x 40).square.square).add (var x 42).square
  have hp : Gives x principal ((↑(48 : ℤ)) * (x 1 ^ 2 * ((x 5 ^ 2 + x 12 ^ 2) *
      ((↑(4 : ℤ)) * (x 40 ^ 2) ^ 2 + x 42 ^ 2)))) :=
    (num x 48).mul ((var x 1).square.mul (hg.mul h₄))
  have hh := h.m.leading
  have hc := principal_check.2
  rw [check_eq x hc, hp (by simp only [check, Bool.and_eq_true] at hc; exact hc.1.2),
    h.a, one_pow, one_pow, mul_one] at hh
  push_cast at hh
  exact h.unit_g.mul_right_eq_zero.mp
    ((h.unit_k.pow 2).mul_right_eq_zero.mp (hu.mul_right_eq_zero.mp hh))

namespace Radial

variable (r : Radial x e D)
include r

theorem u_nat (n : ℕ) (hn : n ≠ 0) : IsUnit (n : Reduction e) := by
  simpa using (r.numbers n hn).map (reduce e)

theorem signed (hj : j ^ 2 = -1) (hd : D j = 0) :
    ∃ J, J ^ 2 = (-1 : R) ∧ D J = 0 ∧ Signed (residue e x) (reduce e J) := by
  have hh := r.toChart.reduce
  have hq := hh.norm_eq (r.u_nat 48 (by decide))
  have hu : IsUnit ((x 42 + 2*j) + (2*j - x 42)) := by
    rw [show x 42 + 2*j + (2*j-x 42) = 4*j by ring]
    exact (show IsUnit (4 : R) from r.numbers 4 (by decide)).mul (unit_sqrt hj)
  have h₀ : ∃ J, J ^ 2 = (-1 : R) ∧ D J = 0 ∧ IsUnit (x 42 + 2*J) := by
    rcases r.units _ _ hu with h | h
    · exact ⟨j, hj, hd, h⟩
    · refine ⟨-j, by rw [neg_sq, hj], by rw [map_neg, hd, neg_zero], ?_⟩
      rw [show x 42 + 2*(-j) = -(2*j-x 42) by ring]
      exact h.neg
  obtain ⟨J, hJ, hD, hu'⟩ := h₀
  have hi : reduce e J ^ 2 = -1 := by rw [← map_pow, hJ, map_neg, map_one]
  refine ⟨J, hJ, hD, hh, hi, ?_⟩
  have hc : IsUnit (residue e x 42 + 2 * reduce e J) := by
    simpa only [map_add, map_mul, map_ofNat] using! hu'.map (reduce e)
  apply sub_eq_zero.mp
  apply hc.mul_right_eq_zero.mp
  linear_combination hq - 4 * hi

end Radial

end QS.ActiveClock.Polar
