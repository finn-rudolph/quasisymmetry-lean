module

public import QS.Lib.ParticularPlaceFormula
public import Mathlib.RingTheory.PowerSeries.Basic
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Exact substitution into series with coefficients in the certificate
ring. The n-th stored polynomial represents scale^n times the n-th
coefficient. The multiplier guards are checked in every convolution. -/

@[expose] public section

namespace QS.PressurePlace.SeriesJet

open Cert PowerSeries

noncomputable section

structure Value where
  ok : Bool
  poly : CPoly

namespace Value

def raw (p : CPoly) : Value := ⟨true,p⟩
def add (a b : Value) : Value := ⟨a.ok && b.ok,addP a.poly b.poly⟩
def neg (a : Value) : Value := ⟨a.ok,negP a.poly⟩
def mul (a b : Value) : Value :=
  ⟨a.ok && b.ok && noCarry (orAll a.poly) (orAll b.poly),mulP a.poly b.poly⟩

def const (c : ℤ) := raw (bif intIsZero c then [] else [(c,0)])
def zero (a : Value) := a.ok && isNil a.poly
def equal (a b : Value) := (a.add b.neg).zero

variable {K : Type} [Field K] (u : ℕ → K) (a b : Value)

def eval (a : Value) := Cert.eval u a.poly

theorem raw_eval (p : CPoly) : eval u (raw p) = Cert.eval u p := rfl
theorem add_eval : eval u (a.add b) = eval u a + eval u b := eval_addP u _ _
theorem neg_eval : eval u a.neg = -eval u a := eval_negP u _
theorem mul_eval (h : (a.mul b).ok = true) :
    eval u (a.mul b) = eval u a * eval u b :=
  eval_mulP u _ _ (Bool.and_eq_true _ _ |>.mp h).2

theorem const_eval (c : ℤ) : eval u (const c) = c := by
  by_cases h : c = 0
  · subst c
    simp [eval,const,raw,(intIsZero_iff 0).mpr (rfl : (0 : ℤ) = 0)]
  have he : intIsZero c = false := Bool.eq_false_iff.mpr (mt (intIsZero_iff c).mp h)
  simp [eval,const,raw,he,mono_zero]

theorem equal_spec {a b : Value} (h : a.equal b = true) :
    a.ok = true ∧ b.ok = true ∧ eval u a = eval u b := by
  simp only [equal,zero,add,neg,Bool.and_eq_true] at h
  have he := congrArg (Cert.eval u) (isNil_eq_true h.2)
  rw [eval_addP,eval_negP,eval_nil,← sub_eq_add_neg,sub_eq_zero] at he
  exact ⟨h.1.1,h.1.2,he⟩

end Value

abbrev Jet := ℕ → Value

def const (z : ℤ) : Jet := fun n => bif Nat.beq n 0 then Value.const z else Value.raw []
def sum (f : Jet) : Jet := Nat.rec (Value.raw []) (fun i a => a.add (f i))
def add (a b : Jet) : Jet := fun n => (a n).add (b n)
def neg (a : Jet) : Jet := fun n => (a n).neg
def mul (a b : Jet) : Jet := fun n => sum (fun i => (a i).mul (b (Nat.sub n i))) (Nat.succ n)
def scale (z : ℤ) (a : Jet) : Jet := fun n => (Value.const z).mul (a n)
def euler (a : Jet) : Jet := fun n => (Value.const (Int.ofNat n)).mul (a n)

def subst (u : ℕ → Jet) : Formula → Jet
  | .c z => const z
  | .x i => u i
  | .add a b => add (subst u a) (subst u b)
  | .mul a b => mul (subst u a) (subst u b)

variable {K : Type} [Field K] (u : ℕ → K) (r : K)

/-- The only direction needed. A failed carry check establishes no equation. -/
def Models (a : Jet) (f : PowerSeries K) : Prop :=
  ∀ n, (a n).ok = true → (a n).eval u = r^n * coeff n f

theorem sum_spec (a : Jet) (n : ℕ) (h : (sum a n).ok = true) :
    (∀ i < n, (a i).ok = true) ∧ (sum a n).eval u = ∑ i ∈ Finset.range n, (a i).eval u := by
  induction n with
  | zero => exact ⟨fun i hi => by omega, by simp [sum,Value.eval,Value.raw]⟩
  | succ n ih =>
    change ((sum a n).ok && (a n).ok) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hs,he⟩ := ih h.1
    constructor
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
      · exact hs _ h'
      exact h.2
    change ((sum a n).add (a n)).eval u = _
    rw [Value.add_eval,he,Finset.sum_range_succ]

namespace Models

variable {u r} {a b : Jet} {f g : PowerSeries K}

theorem scalar (z : ℤ) : Models u r (const z) z := by
  intro n _
  rw [← map_intCast (PowerSeries.C (R := K)) z,coeff_C]
  cases n with
  | zero => simp [const,Value.const_eval]
  | succ n =>
    change (Value.raw []).eval u = _
    simp [Value.raw_eval]

theorem add (h : Models u r a f) (j : Models u r b g) : Models u r (add a b) (f+g) := by
  intro n e
  change ((a n).ok && (b n).ok) = true at e
  rw [Bool.and_eq_true] at e
  rw [SeriesJet.add,Value.add_eval,h n e.1,j n e.2,map_add,mul_add]

theorem neg (h : Models u r a f) : Models u r (neg a) (-f) := by
  intro n e
  rw [SeriesJet.neg,Value.neg_eval,h n e,map_neg,mul_neg]

theorem mul (h : Models u r a f) (j : Models u r b g) : Models u r (mul a b) (f*g) := by
  intro n e
  obtain ⟨hs,he⟩ := sum_spec u (fun i => (a i).mul (b (n-i))) (n+1) e
  refine he.trans ?_
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => coeff i f * coeff k g), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hh := hs i hi'
  rw [Value.mul_eval _ _ _ hh]
  simp only [Value.mul,Bool.and_eq_true] at hh
  rw [h _ hh.1.1,j _ hh.1.2,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (by omega : i ≤ n)]

theorem subst {v : ℕ → Jet} {x : ℕ → PowerSeries K}
    (h : ∀ i, Models u r (v i) (x i)) (e : Formula) :
    Models u r (SeriesJet.subst v e) (e.val x) := by
  induction e with
  | c z => exact scalar z
  | x i => exact h i
  | add a b ia ib => exact ia.add ib
  | mul a b ia ib => exact ia.mul ib

end Models

end

end QS.PressurePlace.SeriesJet
