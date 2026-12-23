module

public import QS.Proofs.FifthAffine
public import QS.Proofs.FifthHomogeneous
import Mathlib.Tactic.Ring

/-! Affine operations on the homogeneous parts. These supply the derivative
entries and angular increments without extra assumptions on the lower table. -/

@[expose] public section

namespace QS.Fifth.Affine

open Polynomial Arithmetic Sparse Pressure RankDisk DiskRows

noncomputable section

def U (m : ℕ) (p : ℝ[X]) : ℝ[X] := C (m : ℝ) * p - X * derivative p
def turn (m : ℕ) (p : ℝ[X]) : ℝ[X] := derivative p - X * U m p
def quad : ℝ[X] := 1 + X^2

variable (l : ℝ) (P : Poly) (m : ℕ)

theorem part_u : part l (m+1) (u * P) = part l m P := by
  ext i
  rw [part_coeff, part_coeff]
  by_cases h : i ≤ m
  · rw [ite_eq_left (by omega), ite_eq_left h,
      show m+1-i=m-i+1 by omega, cf_u_mul_succ]
  · by_cases hi : i = m+1
    · simp [hi, cf_u_mul_zero]
    · rw [ite_eq_right (by omega), ite_eq_right h]

theorem part_v : part l (m+1) (v * P) = X * part l m P := by
  ext i
  cases i with
  | zero => simp [part_coeff, cf_v_mul_zero]
  | succ i => simp [part_coeff, coeff_X_mul, cf_v_mul_succ]

theorem part_axial (z : ℝ → ℝ) : part l m (axial z * P) = C (z l) * part l m P := by
  ext i
  by_cases h : i ≤ m <;> simp [part_coeff, cf_axial_mul, h, coeff_C_mul]

theorem part_du : part l m (du P) = U (m+1) (part l (m+1) P) := by
  rw [U]
  have h := part_euler l (m+1) P
  rw [RankDisk.euler, part_add, part_u, part_v] at h
  have hv : part l m (dv P) = derivative (part l (m+1) P) := by
    ext i
    by_cases hi : i ≤ m <;> simp [part_coeff, coeff_derivative, cf_dv, hi, mul_comm]
  rw [hv] at h
  rw [map_natCast]
  exact eq_sub_of_add_eq h

theorem part_dv : part l m (dv P) = derivative (part l (m+1) P) := by
  ext i
  by_cases hi : i ≤ m <;> simp [part_coeff, coeff_derivative, cf_dv, hi, mul_comm]

theorem turn_zero : turn 0 (part l 0 P) = 0 := by
  simp [turn, U, part_zero]

theorem part_rot : part l m (R P) = turn m (part l m P) := by
  cases m with
  | zero => rw [turn_zero, part_zero, cf_rot00, Pi.zero_apply, map_zero]
  | succ m => rw [R, part_sub, part_u, part_v, part_dv, part_du, turn]

theorem part_q_zero : part l 0 (q*P) = 0 := by
  rw [part_zero, q, sq, sq, add_mul, mul_assoc, mul_assoc, cf_add,
    cf_u_mul_zero, cf_v_mul_zero]
  simp

theorem part_q (h0 : part l 0 P = 0) : part l m (q*P) = quad * part l (m-2) P := by
  cases m with
  | zero => rw [part_q_zero, Nat.zero_sub, h0, mul_zero]
  | succ m =>
    rw [q, sq, sq, add_mul, mul_assoc, mul_assoc, part_add, part_u, part_v]
    cases m with
    | zero =>
      rw [show 0+1-2=0 by decide, h0, part_zero, part_zero, cf_u_mul_zero, cf_v_mul_zero]
      simp
    | succ m =>
      rw [part_u, part_v, show m+1+1-2=m by omega, quad]
      ring

theorem part_speed (r : PressureProfiles) :
    part l m (speed r * R P) =
      C r.n * turn m (part l m P) +
      C r.j₂ * (quad * turn (m-2) (part l (m-2) P)) +
      C r.j₄ * (quad * (quad * turn (m-4) (part l (m-4) P))) := by
  have hR : part l 0 (R P) = 0 := by rw [part_rot, turn_zero]
  have he : speed r * R P = scalar r.n * R P + scalar r.j₂ * (q * R P) +
      scalar r.j₄ * (q * (q * R P)) := by rw [speed]; ring
  rw [he, part_add, part_add, scalar, scalar, scalar, part_axial, part_axial, part_axial,
    part_q l _ _ hR, part_q l _ _ (part_q_zero l _), part_q l _ _ hR, show m-2-2=m-4 by omega]
  simp only [part_rot]

def uTerms (ts : List Atom) (m : ℕ) (c : ℤ := 1) (tag : Tag := .one) : List Term :=
  ts.map (fun t => ⟨⟨t.i,t.p,t.e⟩,c*((m : ℤ) - t.i),tag,t.fac⟩)

def vTerms (ts : List Atom) (c : ℤ := 1) (tag : Tag := .one) : List Term :=
  ts.map (fun t => ⟨⟨t.i-1,t.p,t.e⟩,c*t.i,tag,t.fac⟩)

def shiftX (n : ℕ) (ts : List Term) : List Term :=
  ts.map (fun t => { t with key := {t.key with i := t.key.i+n} })

def qTimes (ts : List Term) := ts ++ shiftX 2 ts

def spinTerms (ts : List Atom) (m : ℕ) (c : ℤ) (tag : Tag) :=
  vTerms ts c tag ++ shiftX 1 (uTerms ts m (-c) tag)

variable (y : ℕ → ℝ) (k b : ℝ) (ts : List Atom) (c : ℤ) (tag : Tag)

theorem data_zero : factor y k b [] = 0 := by simp [factor]

theorem u_mono (i : ℕ) (z : ℝ) :
    U m (monomial i z) = monomial i (((m : ℝ)-i)*z) := by
  cases i with
  | zero => simp [U, monomial_zero_left]
  | succ i =>
    rw [U, derivative_monomial_succ, X_mul_monomial, C_mul_monomial, ← monomial_sub]
    congr 1
    push_cast
    ring

theorem uTerms_ok :
    total y k b (uTerms ts m c tag) = C ((c : ℝ)*tag.val y) * U m (factor y k b ts) := by
  unfold total uTerms factor
  induction ts with
  | nil => simp [U]
  | cons t ts ih =>
    have hu (p q : ℝ[X]) : U m (p+q) = U m p + U m q := by
      rw [U, U, U, map_add]; ring
    simp only [List.map_cons, List.sum_cons, hu, mul_add, ih, Term.pol, Term.scalar, Atom.value,
      u_mono, C_mul_monomial, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    congr 2
    ring

theorem vTerms_ok :
    total y k b (vTerms ts c tag) = C ((c : ℝ)*tag.val y) * derivative (factor y k b ts) := by
  unfold total vTerms factor
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, map_add, mul_add, ih, Term.pol, Term.scalar, Atom.value,
      derivative_monomial, C_mul_monomial, Int.cast_mul, Int.cast_natCast]
    congr 2
    ring

theorem shiftX_ok (n : ℕ) (us : List Term) :
    total y k b (shiftX n us) = X^n * total y k b us := by
  unfold total shiftX
  induction us with
  | nil => simp
  | cons t us ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih, Term.pol, Term.scalar, X_pow_mul_monomial]

theorem qTimes_ok (us : List Term) :
    total y k b (qTimes us) = quad * total y k b us := by
  rw [qTimes, total_append, shiftX_ok, quad, add_mul, one_mul]

theorem spin_ok :
    total y k b (spinTerms ts m c tag) = C ((c : ℝ)*tag.val y) * turn m (factor y k b ts) := by
  rw [spinTerms, total_append, shiftX_ok, uTerms_ok, vTerms_ok, turn, Int.cast_neg,
    neg_mul, map_neg, pow_one]
  ring

end

end QS.Fifth.Affine
