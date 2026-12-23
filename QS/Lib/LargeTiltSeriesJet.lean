module

public import QS.Lib.LargeTiltSeriesRows
public import QS.Lib.ActiveClockFieldPacked
import Mathlib.Tactic.Ring

/-!
Substitution of series with polynomial coefficients in the boundary rows.
A single integer scale on the series parameter clears every denominator.
The checked products use the carry tests of CertSum.
-/

@[expose] public section

namespace QS.LargeTilt.Series

open Cert ActiveClock PowerSeries

noncomputable section

abbrev Jet := ℕ → Packed

namespace Jet

open Packed

def num (k : ℕ) : Jet
  | 0 => if k = 0 then raw [] else Packed.const k
  | _ => raw []

def mul (f g : Jet) : Jet := fun n =>
  collect ((List.range (n+1)).map fun i => times (f i) (g (n-i)))

def power (f : Jet) : ℕ → Jet
  | 0 => num 1
  | 1 => f
  | n+2 => mul (power f (n+1)) f

def run (z : Axis → Jet) : Form → Jet
  | .x i => z i
  | .c k => num k
  | .neg p => fun n => neg (run z p n)
  | .add p q => fun n => plus (run z p n) (run z q n)
  | .sub p q => fun n => plus (run z p n) (neg (run z q n))
  | .mul p q => mul (run z p) (run z q)
  | .pow p k => power (run z p) k

variable {K : Type} [Field K] {x : ℕ → K} {M : K}

def Fits (x : ℕ → K) (M : K) (j : Jet) (f : PowerSeries K) : Prop :=
  ∀ n : ℕ, Gives x (j n) (coeff n f * M^n)

variable {j k : Jet} {f g : PowerSeries K}

theorem fits_num (x : ℕ → K) (M : K) (l : ℕ) :
    Fits x M (num l) (l : PowerSeries K) := by
  intro n
  rw [← map_natCast (PowerSeries.C (R := K)), coeff_C]
  cases n with
  | zero =>
    simp only [↓reduceIte, pow_zero, mul_one]
    by_cases h : l = 0
    · subst l; intro _; simp [num, val, raw]
    rw [num, ite_eq_right h]
    simpa only [Int.cast_natCast] using Packed.num x l
  | succ n =>
    intro _
    simp [num, val, raw]

theorem Fits.mul (hj : Fits x M j f) (hk : Fits x M k g) :
    Fits x M (mul j k) (f*g) := by
  intro n ok
  let l := fun i => times (j i) (k (n-i))
  change (collect ((List.range (n+1)).map l)).ok = true at ok
  change val x (collect ((List.range (n+1)).map l)) = _
  rw [collect_val ok, List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a f * coeff b g), Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have he : (l i).ok = true :=
    List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), rfl⟩)
  change val x (times (j i) (k (n-i))) = _
  rw [((hj i).mul (hk (n-i))) he]
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [show M^n = M^i * M^(n-i) by rw [← pow_add, Nat.add_sub_of_le hi']]
  ring

theorem Fits.power (hj : Fits x M j f) (a : ℕ) : Fits x M (power j a) (f^a) := by
  induction a with
  | zero =>
    rw [pow_zero]
    change Fits x M (num 1) 1
    simpa only [Nat.cast_one] using fits_num x M 1
  | succ a ih =>
    cases a with
    | zero =>
      change Fits x M j (f^1)
      rwa [pow_one]
    | succ a => rw [pow_succ]; exact ih.mul hj

theorem fits_run {q : Axis → Jet} {z : Axis → PowerSeries K}
    (h : ∀ i, Fits x M (q i) (z i)) (p : Form) : Fits x M (run q p) (p.val z) := by
  induction p with
  | x i => exact h i
  | c k => exact fits_num x M k
  | neg p hp =>
    intro n
    rw [Form.val, map_neg, neg_mul]
    exact (hp n).neg
  | add p q hp hq =>
    intro n
    rw [Form.val, map_add, add_mul]
    exact (hp n).add (hq n)
  | sub p q hp hq =>
    intro n
    rw [Form.val, map_sub, sub_mul, sub_eq_add_neg]
    exact (hp n).add (hq n).neg
  | mul p q hp hq => exact hp.mul hq
  | pow p a hp => exact hp.power a

theorem eq_of_check {P Q : Packed} {a b : K} (ha : Gives x P a) (hb : Gives x Q b)
    (test : check P Q = true) : a = b := by
  have h := check_eq x test
  simp only [check, Bool.and_eq_true] at test
  rw [ha test.1.1, hb test.1.2] at h
  exact h

end Jet

end
end QS.LargeTilt.Series
