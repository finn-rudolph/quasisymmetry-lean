module

public import QS.Lib.IndependentClockExclusionResonance
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Justification of the integer scaling in the rate-two check.
Restore the spin factor in each spin slot and the denominators in
the three profile slots. -/

@[expose] public section

namespace QS.ClockExclusion.Resonance

open Cert PressurePlace PowerSeries

noncomputable section

variable {R : Type*} [CommRing R]

def slot (i : ℕ) (r : R) (f : ℕ → R) (j : ℕ) := (if j = i then r else 1)*f j

def restore (T d : R) (f : ℕ → R) :=
  slot 12 T (slot 13 T (slot 14 T (slot 15 T
    (slot 27 d (slot 28 d (slot 37 d f))))))

theorem slot_mono (i m : ℕ) (r : R) (f : ℕ → R) :
    mono (slot i r f) m = r^digit m i*mono f m := by
  let n := m+i+1
  have hn : m ≤ n := by unfold n;omega
  rw [mono_eq_prod _ hn,mono_eq_prod _ hn]
  simp only [slot,mul_pow,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right hj,one_pow]
  intro h
  exact (h (Finset.mem_range.mpr (by unfold n;omega))).elim

theorem restored_mono (f : ℕ → R) (m : ℕ) (T d : R) :
    mono (restore T d f) m = T^spins m*d^scaled m*mono f m := by
  simp only [restore,slot_mono,spins,scaled,pow_add]
  ring

theorem unscale (f : ℕ → R) {T d : R} (ht : T^2 = -1) (hd : 6*d = 1)
    {p : CPoly} {o : ℕ} (hc : shape p o = true) :
    216*eval (restore T d f) p = T^o*eval f (adjust p) := by
  induction p with
  | nil => simp [adjust,eval_nil]
  | cons e p ih =>
    simp only [shape,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hh : T^spins e.2 = T^o*(-1)^(spins e.2/2) := by
      conv_lhs => rw [← Nat.mod_add_div (spins e.2) 2,pow_add,pow_mul,ht,hc.1.2]
    have he : 216*d^scaled e.2 = 6^(3-scaled e.2) := by
      calc
        _ = (6:R)^3*d^scaled e.2 := by ring
        _ = _ := by
          conv_lhs => rw [← Nat.sub_add_cancel hc.1.1,pow_add,mul_assoc,← mul_pow,hd,one_pow,mul_one]
    rw [eval_cons,adjust,List.map_cons,eval_cons,mul_add,mul_add,ih hc.2]
    congr 1
    rw [restored_mono,hh]
    dsimp only
    push_cast
    rw [← he]
    ring

variable {K : Type*} [Field K] [CharZero K]

def row (T : K) (g : ℕ → K) (p : CPoly) := PowerSeries.coeff 1
  (eval (restore (C T) (C (6:K)⁻¹) (fun i => (model i).val (Square.insert g))) p)

theorem row_eq {T : K} (ht : T^2 = -1) (g : ℕ → K) {p : CPoly} {o : ℕ}
    (hc : shape p o = true) :
    216*row T g p = T^o * PowerSeries.coeff 1
      (eval (fun i => (model i).val (Square.insert g)) (adjust p)) := by
  have hs : (C T)^2 = -1 := by rw [← map_pow,ht,map_neg,map_one]
  have hd : 6*C (6:K)⁻¹ = 1 := by rw [← map_ofNat C 6,← map_mul,
    mul_inv_cancel₀ (by norm_num : (6:K) ≠ 0),map_one]
  have he := unscale (fun i => (model i).val (Square.insert g)) hs hd hc
  rw [← map_ofNat C 216,← map_pow] at he
  apply_fun PowerSeries.coeff 1 at he
  rw [coeff_C_mul,coeff_C_mul] at he
  exact he

end
end QS.ClockExclusion.Resonance
