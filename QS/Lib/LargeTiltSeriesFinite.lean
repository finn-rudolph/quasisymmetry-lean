module

public import QS.Lib.LargeTiltSeriesTrial
public import QS.Lib.LargeTiltSeriesUnique
import Mathlib.Tactic.Ring

/-!
Verification of the finite pressure rows. The recurrence only supplies
trial coefficients. A direct substitution checks every differential
equation and all pressure coefficients through index 22. Uniqueness
then transports these coefficients to the actual solution.
-/

@[expose] public section

namespace QS.LargeTilt.Series

open Cert ActiveClock PowerSeries
open ActiveClock.Packed

noncomputable section

abbrev Table := ℕ → ℕ × CPoly

def checkRow (r : Table) (p : Axis → ℕ → CPoly) (n : ℕ) : Bool :=
  check (times (const (r n).1) (Jet.run (jets p) Form.residual n))
    (times (const (Int.ofNat (scale ^ n))) (raw (r n).2))

def checkRows (r : Table) (p : Axis → ℕ → CPoly) : Bool :=
  (List.range 23).all (checkRow r p)

/-- The only two checks involving the full series calculation. -/
structure Verified (r : Table) : Prop where
  flow : testThrough (trial 22) 22 = true
  pressure : checkRows r (trial 22) = true

variable {K : Type} [Field K] [CharZero K]

def realization (x : ℕ → K) (p : Axis → ℕ → CPoly) (i : Axis) : PowerSeries K :=
  mk fun n => eval x (p i n) / scale^n

theorem nonzero_scale : (scale : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by decide)

theorem fits_realization (x : ℕ → K) (p : Axis → ℕ → CPoly) (i : Axis) :
    Jet.Fits x scale (jets p i) (realization x p i) := by
  intro n _
  rw [realization, coeff_mk, div_mul_cancel₀ _ (pow_ne_zero _ nonzero_scale)]
  rfl

theorem verified_flow (x : ℕ → K) {p : Axis → ℕ → CPoly} {n N : ℕ}
    (test : testThrough p N = true) (hn : n ≤ N) : Flow (realization x p) n := by
  intro i
  have t := List.all_eq_true.mp (List.all_eq_true.mp test n (List.mem_range.mpr
    (Nat.lt_succ_of_le hn))) i (by cases i <;> simp [axes])
  have m : Gives x (Jet.num (mass i*n) 0) ((mass i : K) * n) := by
    have hc := Jet.fits_num x (scale : K) (mass i*n) 0
    simpa only [coeff_zero_eq_constantCoeff, map_mul, map_natCast, pow_zero, mul_one, Nat.cast_mul] using hc
  have e := Jet.eq_of_check (m.mul (fits_realization x p i n))
    ((Packed.num x (-2)).mul (Jet.fits_run (fits_realization x p) (Form.rhs i) n)) t
  rw [Int.cast_neg, Int.cast_ofNat, ← mul_assoc, ← mul_assoc] at e
  exact mul_right_cancel₀ (pow_ne_zero _ nonzero_scale) e

theorem verified_pressure (x : ℕ → K) {p : Axis → ℕ → CPoly} {r : Table} {n : ℕ}
    (test : checkRows r p = true) (hn : n ≤ 22)
    (hz : coeff n (Form.residual.val (realization x p)) = 0) :
    eval x (r n).2 = 0 := by
  have t := List.all_eq_true.mp test n (List.mem_range.mpr (show n < 23 by omega))
  have hv : Gives x (raw (r n).2) (eval x (r n).2) := fun _ => rfl
  have e := Jet.eq_of_check
    ((Packed.num x (r n).1).mul (Jet.fits_run (fits_realization x p) Form.residual n))
    ((Packed.num x (Int.ofNat (scale^n))).mul hv) t
  rw [hz, zero_mul, mul_zero] at e
  change 0 = (↑(↑(scale^n) : ℤ) : K) * eval x (r n).2 at e
  rw [Int.cast_natCast, Nat.cast_pow] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ nonzero_scale)

theorem coeff_seed (x : ℕ → K) {p : Axis → ℕ → CPoly} {i : Axis} {n l : ℕ}
    (h : p i n = seed l n) : coeff n (realization x p i) = x l := by
  rw [realization, coeff_mk, h, seed, eval_cons, mono_unit, eval_nil, add_zero]
  change (↑(↑(scale^n) : ℤ) : K) * x l / (scale : K)^n = x l
  rw [Int.cast_natCast, Nat.cast_pow, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ nonzero_scale)]

omit [CharZero K] in
theorem coeff_nil (x : ℕ → K) {p : Axis → ℕ → CPoly} {i : Axis} {n : ℕ}
    (h : p i n = []) : coeff n (realization x p i) = 0 := by
  rw [realization, coeff_mk, h, eval_nil, zero_div]

def inputs (p : Frame (PowerSeries K)) (w : PowerSeries K) (d h : K) : ℕ → K
  | 0 => coeff 2 p.u
  | 1 => coeff 2 p.v
  | 2 => coeff 4 p.b
  | 3 => coeff 7 p.b
  | 4 => coeff 4 p.y
  | 5 => coeff 10 w
  | 6 => d
  | _ => h

theorem trial_center (x : ℕ → K) :
    Center (realization x (trial 22)) (x 6) (x 7) := by
  intro i
  rw [← coeff_zero_eq_constantCoeff]
  cases i <;> first | exact coeff_nil x rfl | exact coeff_seed x (l := 6) rfl |
    exact coeff_seed x (l := 7) rfl

theorem trial_slots (p : Frame (PowerSeries K)) (w : PowerSeries K) (d h : K) :
    Slots (point p (C d) (C h) w) (realization (inputs p w d h) (trial 22)) := by
  let x := inputs p w d h
  exact ⟨(coeff_seed x (l := 0) rfl).symm, (coeff_seed x (l := 1) rfl).symm,
    (coeff_seed x (l := 2) rfl).symm, (coeff_seed x (l := 4) rfl).symm,
    (coeff_seed x (l := 3) rfl).symm, (coeff_seed x (l := 5) rfl).symm⟩

theorem trial_linear (x : ℕ → K) :
    coeff 1 (Form.residual.val (realization x (trial 22))) = 0 := by
  have h : check (Jet.run (jets (trial 22)) Form.residual 1) (raw []) = true := by
    decide +kernel
  have e := Jet.eq_of_check (Jet.fits_run (fits_realization x (trial 22)) Form.residual 1)
    (show Gives x (raw []) 0 from fun _ => eval_nil x) h
  exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ nonzero_scale)

variable {r : Table} {p : Frame (PowerSeries K)} {w : PowerSeries K} {d h : K}

theorem Verified.matches (t : Verified r) (sol : Solution p d h w) :
    ∀ n ≤ 22, ∀ i, coeff n (point p (C d) (C h) w i) =
      coeff n (realization (inputs p w d h) (trial 22) i) := by
  let x := inputs p w d h
  intro n hn
  apply unique (centered sol) (trial_center x) (trial_slots p w d h) (Or.inr ?_)
    (fun m _ => flows sol m) (fun _ hm => verified_flow x t.flow (hm.trans hn))
  rw [Form.val_residual, sol.row, map_zero, trial_linear]

theorem Verified.vanish (t : Verified r) (sol : Solution p d h w) :
    ∀ n ≤ 22, eval (inputs p w d h) (r n).2 = 0 := by
  intro n hn
  let x := inputs p w d h
  let z := point p (C d) (C h) w
  let q := realization x (trial 22)
  have hc : ∀ i, Contact n (z i) (q i) (origin d h i) 0 := fun i =>
    ⟨centered sol i, trial_center x i, fun j hj => t.matches sol j (hj.le.trans hn) i,
      by rw [map_sub]; exact sub_eq_zero.mpr (t.matches sol n hn i)⟩
  apply verified_pressure x t.pressure hn
  have h0 := (Form.contact hc Form.residual).top
  rw [map_sub, lin_residual] at h0
  have he : Form.residual.val z = 0 := (Form.val_residual p (C d) (C h) w).trans sol.row
  rw [he, map_zero] at h0
  change coeff n (Form.residual.val q) = 0
  simpa using h0

theorem Verified.initial (t : Verified r) (sol : Solution p d h w) :
    coeff 1 p.a = 0 ∧ coeff 1 p.u = 0 ∧ coeff 1 p.v = 0 := by
  have f := t.matches sol 1 (by decide)
  exact ⟨(f .a).trans (coeff_nil _ rfl), (f .u).trans (coeff_nil _ rfl),
    (f .v).trans (coeff_nil _ rfl)⟩

end
end QS.LargeTilt.Series
