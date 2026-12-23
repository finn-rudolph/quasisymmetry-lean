module

public import QS.Lib.ParticularAlgBand
public import QS.Lib.ParticularAlgNear
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries Joint Speed Tilt

noncomputable section


open Cert RowLift Weight

variable {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}

def Pair (V : ValuationSubring Germ) (a b : Germ) (l m : ℕ) (f z : Germ) : Prop :=
  Near V.valuation (f*(a^l*b^m)) z

namespace Pair

variable {a b F G y z : Germ} {i j l m : ℕ}

theorem plain (h : Near V.valuation F y) : Pair V a b 0 0 F y := by simpa [Pair] using h

theorem add (h : Pair V a b l m F y) (g : Pair V a b l m G z) :
    Pair V a b l m (F+G) (y+z) := by rw [Pair,add_mul]; exact Near.add h g

theorem mul (h : Pair V a b i j F y) (g : Pair V a b l m G z) :
    Pair V a b (i+l) (j+m) (F*G) (y*z) := by
  rw [Pair,pow_add,pow_add,mul_mul_mul_comm (a^i),mul_mul_mul_comm F]
  exact Near.mul h g

theorem pow (h : Pair V a b i j F y) (l : ℕ) :
    Pair V a b (i*l) (j*l) (F^l) (y^l) := by
  rw [Pair,pow_mul,pow_mul,← mul_pow,← mul_pow]
  exact Near.pow h _

theorem raise (h : Pair V a b i j F y) (ha : Near V.valuation a 0)
    (hb : Near V.valuation b 0) (hl : i ≤ l) (hm : j ≤ m) (hs : i < l ∨ j < m) :
    Pair V a b l m F 0 := by
  have hh := Near.mul h ((ha.pow (l-i)).mul (hb.pow (m-j)))
  rw [mul_assoc,mul_mul_mul_comm (a^i),← pow_add,← pow_add,Nat.add_sub_of_le hl,
    Nat.add_sub_of_le hm] at hh
  rcases hs with hs|hs
  · rwa [zero_pow (by omega : l-i ≠ 0),zero_mul,mul_zero] at hh
  · rwa [zero_pow (by omega : m-j ≠ 0),mul_zero,mul_zero] at hh

variable {u w : ℕ → ℕ} {Y Z : ℕ → Germ}

private theorem mono_scaled {t : ℕ} (ht : t < 256^39)
    (hs : ∀ i, Pair V a b (u i) (w i) (Y i) (Z i)) :
    Pair V a b (total u t 39) (total w t 39) (mono Y t) (mono Z t) := by
  rw [mono_eq_prod_lt _ ht, mono_eq_prod_lt _ ht]
  suffices ∀ k, Pair V a b (total u t k) (total w t k) (∏ i ∈ Finset.range k, Y i ^ digit t i)
      (∏ i ∈ Finset.range k, Z i ^ digit t i) from this 39
  intro k
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact plain (Near.refl (by simp))
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact ih.mul ((hs k).pow _)

theorem row (v : Pole k x V) (ha : Near V.valuation a 0)
    (hb : Near V.valuation b 0) {P : CPoly} (hp : fits u l P = true)
    (hq : fits w m P = true) (hs : ∀ i, Pair V a b (u i) (w i) (Y i) (Z i)) :
    Pair V a b l m (Cert.eval Y P) (Cert.eval Z (top w m (top u l P))) := by
  induction P with
  | nil =>
    change Pair V a b l m (Cert.eval Y []) (Cert.eval Z [])
    simp only [Pair,eval_nil,zero_mul]
    exact Near.zero (by simp)
  | cons t P ih =>
    change (Nat.blt t.2 (Nat.pow 256 39) && Nat.ble (total u t.2 39) l && fits u l P) = true at hp
    change (Nat.blt t.2 (Nat.pow 256 39) && Nat.ble (total w t.2 39) m && fits w m P) = true at hq
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hp hq
    have h₁ := mono_scaled hp.1.1 hs
    have h₂ := ih hp.2 hq.2
    have h₃ := (plain (a := a) (b := b) (v.base (intCast_mem (alg k) t.1))).mul h₁
    rw [Nat.zero_add,Nat.zero_add] at h₃
    rw [eval_cons, show top u l (t :: P) =
      (bif Nat.beq (total u t.2 39) l then t :: top u l P else top u l P) from rfl]
    rcases hp.1.2.lt_or_eq with he|he
    · have h0 : Nat.beq (total u t.2 39) l = false := Bool.eq_false_iff.mpr
        fun hh => he.ne (Nat.eq_of_beq_eq_true hh)
      rw [h0,Bool.cond_false]
      simpa only [zero_add] using (h₃.raise ha hb he.le hq.1.2 (.inl he)).add h₂
    rw [he,Nat.beq_refl,Bool.cond_true,show top w m (t :: top u l P) =
      (bif Nat.beq (total w t.2 39) m then t :: top w m (top u l P) else top w m (top u l P)) from rfl]
    rcases hq.1.2.lt_or_eq with hf|hf
    · have h0 : Nat.beq (total w t.2 39) m = false := Bool.eq_false_iff.mpr
        fun hh => hf.ne (Nat.eq_of_beq_eq_true hh)
      rw [h0,Bool.cond_false]
      simpa only [zero_add] using (h₃.raise ha hb hp.1.2 hf.le (.inr hf)).add h₂
    rw [he,hf] at h₃
    rw [hf,Nat.beq_refl,Bool.cond_true,eval_cons]
    exact h₃.add h₂

end Pair

end

end QS.ParticularAlg.Signed
