module

public import QS.Lib.LargeTiltSeriesModels
public import QS.Lib.LargeTiltSeriesElim
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The pressure consequences force the free slots of one of the model arcs.
Only the factorization of X²+1 over ℂ is needed to choose the signs.
The arc coefficients themselves can belong to any extension field.
-/

public section

namespace QS.LargeTilt.Series

open Cert ActiveClock PowerSeries
open ActiveClock.Packed

variable {K : Type} [Field K] [CharZero K] {r : Table}

namespace Elim

variable (x : ℕ → K) (t : Tests r) (rows : ∀ i ≤ 22, eval x (r i).2 = 0)

include t rows

theorem odd_slots : x 1 * x 3 = 0 ∧ x 2 * x 3 = 0 := by
  exact ⟨apply_test x rows (by simp) (by simp) ((Packed.var x 1).mul (Packed.var x 3)) t.oddB,
    apply_test x rows (by simp) (by simp) ((Packed.var x 2).mul (Packed.var x 3)) t.oddW⟩

/-- After imposing the pole product, only the isotropic direction survives.
The mixed identity handles all A,B at once, without division by A or B. -/
theorem isotropic (prod : x 5 * x 4 * (x 0 ^ 2 + x 1 ^ 2) = 0) :
    x 0 ^ 2 + x 1 ^ 2 = 0 := by
  by_cases hy : x 4 = 0
  · have H := apply_test x rows (s := [4]) (by simp [hy]) (iso := false) (by simp)
      (power_value x (norm_value x) 6) t.face
    exact eq_zero_of_pow_eq_zero H
  by_contra hg
  have hc := (mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right hg)).resolve_right hy
  by_cases hj : x 3 = 0
  · have H := apply_test x rows (s := [3,5]) (by simp [hj,hc]) (iso := false) (by simp)
      (power_value x (norm_value x) 8) t.mixed
    exact pow_ne_zero 8 hg H
  have h := odd_slots x t rows
  have hb := (mul_eq_zero.mp h.1).resolve_right hj
  have hw := (mul_eq_zero.mp h.2).resolve_right hj
  have H := apply_test x rows (s := [1,2,5]) (by simp [hb,hw,hc]) (iso := false) (by simp)
    (power_value x (Packed.var x 0) 10) t.odd
  exact hg (by rw [eq_zero_of_pow_eq_zero H, hb]; ring)

theorem horizontal_slots (hg : x 0 ^ 2 + x 1 ^ 2 = 0) (ha : x 0 ≠ 0) :
    x 4 = 0 ∧ x 2 + 6*x 0*x 1 = 0 ∧ x 3 = 0 := by
  have hb : x 1 ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), add_zero] at hg
    exact pow_ne_zero _ ha hg
  have hj := (mul_eq_zero.mp (odd_slots x t rows).1).resolve_left hb
  have H := apply_test x rows (s := [3]) (by simp [hj]) (iso := true) (fun _ => hg)
    ((power_value x (Packed.var x 0) 7).mul (Packed.var x 4).square) t.iso
  have hy := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp H).resolve_left (pow_ne_zero _ ha))
  have hs : Gives x (const 6) 6 := by simpa only [Int.cast_ofNat] using Packed.num x 6
  have L := apply_test x rows (s := [4]) (by simp [hy]) (iso := true) (fun _ => hg)
    ((power_value x (Packed.var x 0) 5).mul
      ((Packed.var x 2).add ((hs.mul (Packed.var x 0)).mul (Packed.var x 1)))) t.horiz
  exact ⟨hy,(mul_eq_zero.mp L).resolve_left (pow_ne_zero _ ha),hj⟩

theorem vertical_slots (hg : x 0 ^ 2 + x 1 ^ 2 = 0) (ha : x 0 = 0) :
    x 1 = 0 ∧ 144*x 2 ^ 2 + (x 6*x 4)^2 = 0 ∧ x 3 = 0 := by
  rw [ha, zero_pow (by decide : 2 ≠ 0), zero_add] at hg
  have hb := eq_zero_of_pow_eq_zero hg
  have hz : ∀ i ∈ [0,1], x i = 0 := by simp [ha,hb]
  have hs : Gives x (const 144) 144 := by simpa only [Int.cast_ofNat] using Packed.num x 144
  have H := apply_test x rows hz (iso := false) (by simp)
    ((hs.mul (Packed.var x 2).square).add ((Packed.var x 6).mul (Packed.var x 4)).square) t.vert
  have L := apply_test x rows hz (iso := false) (by simp) (Packed.var x 3).square t.vertJ
  exact ⟨hb,H,eq_zero_of_pow_eq_zero L⟩

end Elim

omit [CharZero K] in
theorem fourth_square {f : PowerSeries K} (h0 : coeff 0 f = 0) (h1 : coeff 1 f = 0) :
    coeff 4 (f^2) = coeff 2 f ^ 2 := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a f * coeff b f)]
  norm_num [Finset.sum_range_succ, h0, h1, pow_two]

/-- Restrict the product law before reading the three leading slots.
In particular, no leading term of w or y is assumed nonzero. -/
theorem pole_product {p : Frame (PowerSeries K)} {w : PowerSeries K} {d h : K}
    (t : Verified r) (sol : Solution p d h w) :
    coeff 10 w * coeff 4 p.y * (coeff 2 p.u ^ 2 + coeff 2 p.v ^ 2) = 0 := by
  rcases mul_eq_zero.mp sol.prod with hw|hg
  · rcases mul_eq_zero.mp hw with hw|hy
    · rw [hw, map_zero, zero_mul, zero_mul]
    · rw [hy, map_zero, mul_zero, zero_mul]
  have z := t.initial sol
  have he := congrArg (coeff 4) hg
  rw [map_add, fourth_square (sol.zero p.u (by simp [Frame.coords])) z.2.1,
    fourth_square (sol.zero p.v (by simp [Frame.coords])) z.2.2, map_zero] at he
  rw [he, mul_zero]

omit [CharZero K] in
theorem sign [Algebra ℂ K] (a b : K) (h : b^2 + a^2 = 0) :
    ∃ j : ℂ, j^2 = -1 ∧ b = algebraMap ℂ K j * a := by
  let i := algebraMap ℂ K Complex.I
  have hi : i ^ 2 = -1 := by unfold i; rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hf : (b-i*a)*(b+i*a) = 0 := by linear_combination h - a^2*hi
  rcases mul_eq_zero.mp hf with hp|hm
  · exact ⟨Complex.I, Complex.I_sq, sub_eq_zero.mp hp⟩
  · refine ⟨-Complex.I, by rw [neg_sq, Complex.I_sq], ?_⟩
    rw [map_neg, neg_mul]
    exact eq_neg_of_add_eq_zero_left hm

theorem classification_of (t : Verified r) (tests : Elim.Tests r) : Classification := by
  intro K _ _ p d h w sol
  let := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let D := algebraMap ℂ K d
  let x := inputs p w D (algebraMap ℂ K h)
  have rows := t.vanish sol
  have a1 := (t.initial sol).1
  have hg := Elim.isotropic x tests rows (pole_product t sol)
  by_cases ha : x 0 = 0
  · obtain ⟨hb, hw, hj⟩ := Elim.vertical_slots x tests rows hg ha
    obtain ⟨j, hsign, eq⟩ := sign (D/12 * coeff 4 p.y) (coeff 4 p.b) (by
      change 144 * (coeff 4 p.b)^2 + (D * coeff 4 p.y)^2 = 0 at hw
      linear_combination hw / 144)
    refine ⟨j, hsign, Or.inr ?_⟩
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
    apply toH2 sol a1 ha hb _ hj
    exact eq.trans (mul_assoc _ _ _).symm
  · obtain ⟨hy, hw, hj⟩ := Elim.horizontal_slots x tests rows hg ha
    obtain ⟨j, hsign, eq⟩ := sign (-(x 0)) (x 1) (by rw [neg_sq, add_comm, hg])
    have hv : x 1 = -(algebraMap ℂ K j) * x 0 := by rw [eq, mul_neg, neg_mul]
    have hb : x 2 = 6 * algebraMap ℂ K j * x 0 ^ 2 := by
      rw [hv] at hw
      linear_combination hw
    refine ⟨j, hsign, Or.inl ?_⟩
    rw [PowerSeries.algebraMap_apply]
    apply toH1 sol a1 _ ha hv hb hy hj
    rw [← map_pow, hsign, map_neg, map_one]

end QS.LargeTilt.Series
