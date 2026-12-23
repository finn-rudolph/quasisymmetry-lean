module

public import QS.Proofs.AlgFastRowsSource
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Weight seven in the actual particular C₄₃. Read both stationary
values directly from the same corrected arclength polynomial. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Station

open Cert RowLift PressurePlace Rows.Bridge

noncomputable section

def row := Face.rowN ++ negP Lift.remainder

def input (d : PressureData) (s : ℝ) (i : ℕ) : Germ := (extended d s i).val

theorem source {d : PressureData} {J : Set ℝ} {s : ℝ} (h : Chart d J s) :
    eval (input d s) row = 360 * residual d s := by
  have he (p : CPoly) (hp : suppOk supportedSlots 39 (orAll p) = true) :
      eval (extended d s) p = eval (Rows.inputs d s) p := by
    unfold eval
    congr 1
    refine List.map_congr_left fun t ht => ?_
    congr 1
    unfold mono
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hd : digit t.2 i = 0
    · rw [hd,pow_zero,pow_zero]
    have hi := below (suppOk_spec hp i (ne_of_gt
      ((Nat.pos_of_ne_zero hd).trans_le (digit_le_orAll ht i))))
    rw [extended,ite_eq_right (by omega : ¬44 ≤ i)]
  have hs := source_germ h
  rw [← he _ pilot_slots,← eval_append] at hs
  have hv := congrArg (state d s).val hs
  have sub (a b : state d s) : (state d s).val (a-b) =
      (state d s).val a - (state d s).val b := rfl
  have ev (p : CPoly) : (state d s).val (eval (extended d s) p) = eval (input d s) p :=
    PressureRowModel.map_eval (state d s).val (extended d s) p
  rw [sub,ev,ev,map_mul,map_ofNat] at hv
  rw [row,eval_append,eval_negP,← sub_eq_add_neg]
  exact hv

/-- Curvature and profiles have weight zero. Each arclength derivative
in the two columns p and T costs one more power of p. -/
def wt : ℕ → ℕ
  | 4 | 5 | 12 => 1
  | 6 | 13 => 2
  | 7 | 14 => 3
  | 8 | 15 => 4
  | 9 | 16 => 5
  | 10 | 17 => 6
  | _ => 0

def degree (m : ℕ) := Weight.total wt m 48
def top (p : CPoly) := p.filter (fun t => degree t.2 == 7)
def columns := [4,5,6,7,8,9,10,12,13,14,15,16,17]

def spin (i : ℕ) : ℕ := if i < 12 then 0 else 1
def count (m : ℕ) := Weight.total spin m 18

/-- The order i jets specialize to i! aⁱ times 1 or z. Track the
exponent of z separately, so only the rational square z² is needed. -/
def coeff (x a : ℚ) (i : ℕ) : ℚ :=
  if i = 4 then x else (Nat.factorial (wt i - 1) : ℚ) * a ^ (wt i - 1)

def point (x a : ℚ) (z : ℂ) (i : ℕ) : ℂ := (coeff x a i : ℂ)*z^spin i

def term (x a : ℚ) (m : ℕ) : ℕ → ℚ :=
  Nat.rec 1 fun i u => u * coeff x a i ^ digit m i

def value (x a q : ℚ) (p : CPoly) : ℚ :=
  (p.map fun t => (t.1 : ℚ) * (term x a t.2 18 * q ^ (count t.2 / 2))).sum

def fits (p : CPoly) :=
  p.all (fun t => decide (t.2 < 256^48) && decide (degree t.2 ≤ 7))

def even (p : CPoly) :=
  p.all (fun t => decide (t.2 < 256^18) && decide (count t.2 % 2 = 0))

/-- Check the bounds, support and both exact specializations together.
The factor 360 comes from source. -/
theorem checks :
    fits row = true ∧
    suppOk columns 18 (orAll (top row)) = true ∧ even (top row) = true ∧
    value 0 (2/3) (-145/117) (top row) = 360 * (-4096*(1+ -145/117)/243) ∧
    value 1 1 0 (top row) = 360 * (-384) := by
  decide +kernel

theorem monomial (x a : ℚ) (z : ℂ) {m : ℕ} (hm : m < 256^18) :
    mono (point x a z) m = (term x a m 18 : ℂ)*z^count m := by
  rw [mono_eq_prod_lt _ hm,count]
  generalize 18 = n
  induction n with
  | zero =>
    change (∏ i ∈ Finset.range 0, point x a z i ^ digit m i) = ((1:ℚ):ℂ)*z^0
    simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih]
    change _ = ((term x a m n * coeff x a n ^ digit m n : ℚ):ℂ) *
      z^(Weight.total spin m n + spin n * digit m n)
    rw [Rat.cast_mul,Rat.cast_pow,pow_add,pow_mul,point,mul_pow]
    ring

theorem evaluate (x a q : ℚ) {z : ℂ} (hz : z^2 = (q:ℂ)) {p : CPoly} (hp : even p = true) :
    eval (point x a z) p = (value x a q p : ℂ) := by
  induction p with
  | nil => simp [value]
  | cons t p ih =>
    simp only [even,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    have hc : count t.2 = 2 * (count t.2 / 2) := by omega
    rw [eval_cons,ih hp.2,monomial _ _ _ hp.1.1,hc,pow_mul,hz]
    simp only [value,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,
      Rat.cast_intCast]

end

end QS.ParticularAlg.Fast.Branch.Station
