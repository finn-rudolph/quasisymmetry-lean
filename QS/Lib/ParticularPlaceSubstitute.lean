module

public import QS.Lib.ParticularPlaceFormula
public import QS.Lib.ParticularPlaceFace
import QS.Lib.CertSum

/-! A small checked substitution operation on the top face. The formula
language only uses integer addition and multiplication. All arithmetic
checks reduce in the kernel using CertSum's carry guards. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert Formula

def zeroF := add (c 1) (c (-1))

def power (e : Formula) : ℕ → Formula
  | 0 => c 1
  | n + 1 => mul (power e n) e

def substituteM (σ : ℕ → Formula) (m : ℕ) : ℕ → Formula
  | 0 => c 1
  | n + 1 =>
    if digit m n = 0 then substituteM σ m n
    else mul (substituteM σ m n) (power (σ n) (digit m n))

def substitute (σ : ℕ → Formula) (N : ℕ) : CPoly → Formula
  | [] => zeroF
  | a :: p => add (mul (c a.1) (substituteM σ a.2 N)) (substitute σ N p)

theorem val_power {R : Type*} [CommRing R] (x : ℕ → R) (e : Formula) (j : ℕ) :
    (power e j).val x = e.val x ^ j := by
  induction j with
  | zero => simp [power, val]
  | succ j ih => rw [power, val, ih, pow_succ]

theorem val_substituteM {R : Type*} [CommRing R] (x : ℕ → R) (σ : ℕ → Formula) (m N : ℕ) :
    (substituteM σ m N).val x = ∏ i ∈ Finset.range N, (σ i).val x ^ digit m i := by
  induction N with
  | zero => simp [substituteM, val]
  | succ j ih =>
    rw [substituteM, Finset.prod_range_succ]
    split
    · rename_i h
      rw [h, pow_zero, mul_one, ih]
    · rw [val, ih, val_power]

theorem val_substitute {R : Type*} [CommRing R] (x : ℕ → R) (σ : ℕ → Formula) {N : ℕ} {p : CPoly}
    (hb : p.all (fun e => decide (e.2 < 256 ^ N)) = true) :
    (substitute σ N p).val x = eval (fun i => (σ i).val x) p := by
  induction p with
  | nil => simp [substitute, zeroF, val]
  | cons e p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    rw [substitute, val, val, val, val_substituteM, ih hb.2, eval_cons]
    congr 2
    rw [mono_eq_prod _ (le_max_left e.2 N)]
    apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right e.2 N))
    intro i _ hi
    have hi' := le_of_not_gt (mt Finset.mem_range.mpr hi)
    have h : e.2 < 256 ^ i := hb.1.trans_le (Nat.pow_le_pow_right (by decide) hi')
    rw [digit, Nat.div_eq_of_lt h, Nat.zero_mod, pow_zero]

noncomputable def check (σ : ℕ → Formula) (N : ℕ) (p : CPoly) (e : Formula) : Bool :=
  let q := substitute σ N p
  p.all (fun a => decide (a.2 < 256 ^ N)) && q.safe && e.safe && decide (q.poly = e.poly)

theorem check_ok {σ : ℕ → Formula} {N : ℕ} {p : CPoly} {e : Formula}
    (h : check σ N p e = true) (x : ℕ → ℂ) :
    eval (fun i => (σ i).val x) p = e.val x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← val_substitute x σ h.1.1.1, ← Formula.eval_poly _ h.1.1.2,
    ← Formula.eval_poly _ h.1.2, h.2]

end QS.PressurePlace.Face
