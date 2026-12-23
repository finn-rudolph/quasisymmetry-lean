module

public import QS.Lib.ClockPhaseChecks
public import QS.Lib.ClockPhaseShift
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Read a single weight face using the curve's integer order and
residue relation. The scale can be ramified over the rational parameter. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}
open Cert PressurePlace.Face

theorem near_pow (h : Near v f a) (n : ℕ) : Near v (f^n) (a^n) := by
  induction n with
  | zero => simpa only [pow_zero] using near_one v
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

variable {W : ℕ → ℤ} {z : ℕ → Ser} {y : ℕ → ℂ} {A : ℤ}

structure Limits (v : Place) (t : Ser) (W : ℕ → ℤ) (z : ℕ → Ser) (y : ℕ → ℂ) : Prop where
  nz : t ≠ 0
  small : v.small t
  atSlot : ∀ i, Near v (t ^ cap W i * z i) (y i)

theorem weighted_mono (ht : t ≠ 0) (W : ℕ → ℤ) (z : ℕ → Ser) (m : ℕ) :
    mono (fun i => t ^ cap W i * z i) m = t ^ deg W m * mono z m := by
  simp only [mono,mul_pow,Finset.prod_mul_distrib]
  congr 1
  change mono (fun i => t ^ cap W i) m = _
  have he (n : ℕ) :
      (∏ i ∈ Finset.range n, (t ^ W i) ^ digit m i) = t ^ degN W m n := by
    induction n with
    | zero => simp [degN]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, degN, zpow_add₀ ht, zpow_mul, zpow_natCast]
  rw [mono_eq_prod _ (le_max_left m 19), deg, ← he]
  have ha : (∏ i ∈ Finset.range 19, (t ^ cap W i) ^ digit m i) =
      ∏ i ∈ Finset.range 19, (t ^ W i) ^ digit m i := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    simp [cap, Finset.mem_range.mp hi]
  rw [← ha]
  symm
  apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right m 19))
  intro i _ hi
  simp [cap, show ¬i < 19 by simpa using hi]

theorem Limits.term (l : Limits v t W z y) {m : ℕ} (h : deg W m ≤ A) :
    Near v (t ^ A * mono z m) (if deg W m = A ∧ deg flat m = 0 then mono y m else 0) := by
  have he (n : ℕ) : Near v (∏ i ∈ Finset.range n, (t ^ cap W i * z i) ^ digit m i)
      (∏ i ∈ Finset.range n, y i ^ digit m i) := by
    induction n with
    | zero => simpa using near_one v
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact ih.mul (near_pow (l.atSlot n) _)
  have hh : Near v (mono (fun i => t ^ cap W i * z i) m) (mono y m) := he m
  rw [weighted_mono l.nz] at hh
  have hf (n : ℕ) : degN flat m n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [degN,ih,flat]
  simp only [show deg flat m = 0 from hf 19, and_true]
  rcases h.eq_or_lt with h|h
  · rwa [ite_eq_left h,← h]
  rw [ite_eq_right h.ne]
  have hx := near_pow (Near.zero.mpr l.small) (A - deg W m).toNat
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega),zero_pow (by omega)] at hx
  simpa only [← mul_assoc,← zpow_add₀ l.nz,sub_add_cancel,zero_mul] using hx.mul hh

theorem Limits.top_limit (l : Limits v t W z y) {p : CPoly} (hg : good W flat A 0 p = true) :
    Near v (t ^ A * eval z p) (eval y (top W flat A 0 p)) := by
  induction p with
  | nil => simpa [top] using near_zero v
  | cons e p ih =>
    have h : (deg W e.2 ≤ A ∧ deg flat e.2 ≤ 0) ∧ good W flat A 0 p = true := by
      simpa [good] using hg
    have hc : Near v (e.1 : Ser) (e.1 : ℂ) := by
      simpa only [map_intCast] using Near.const v (e.1 : ℂ)
    have he := (hc.mul (l.term h.1.1)).add (ih h.2)
    rw [eval_cons, mul_add, mul_left_comm (t ^ A)]
    simp only [top, List.filter_cons, decide_eq_true_eq] at he ⊢
    split_ifs at he ⊢ <;> simp_all only [eval_cons, mul_zero, zero_add]

theorem Limits.vanish (l : Limits v t W z y) {p : CPoly} (hg : good W flat A 0 p = true)
    (hz : eval z p = 0) : eval y (top W flat A 0 p) = 0 := by
  have he := l.top_limit hg
  rw [hz,mul_zero] at he
  exact he.eq (near_zero v)

end
end QS.ClockCurve.Curve.PhaseTest
