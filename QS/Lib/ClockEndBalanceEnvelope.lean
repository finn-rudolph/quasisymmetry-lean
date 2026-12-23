module

public import QS.Lib.ClockEndBalanceWeight
public import QS.Lib.ActiveClockFieldForms
public import QS.Lib.ClockCurveExclusionFourth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds between two adjacent slopes

Delete the mode being estimated from each equation, then bound every
remaining monomial at the endpoints. Both endpoint costs enter with
nonpositive coefficients in the lower bound on the order.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Envelope

open ActiveClock Cert RowLift MomentField Cap

noncomputable section

structure Level where
  y : ℤ
  a : ℤ
  b : ℤ
  d : ℤ

def Level.wt (f : Level) (i : ℕ) : ℤ :=
  if i = 0 then 1 else if i = 1 then -1 else if i < 12 then 0
  else if i < 19 then f.y else if i < 21 then f.a else if i < 23 then f.b
  else if i < 25 then f.d else 0

def low : Level := ⟨0,2,2,4⟩
def mid : Level := ⟨1,2,3,5⟩
def high : Level := ⟨2,4,6,8⟩

def absence (m : ℕ) (q : CPoly) : Bool :=
  (List.range (25-m)).all fun j => Nat.beq (digit (orAll q) (m+j)) 0

def safe (f : Level) (d : Level → ℤ) (q : CPoly) := q.all (bound f.wt (d f))

def stable (m : ℕ) (d : Level → ℤ) (q : CPoly) :=
  absence m q && safe low d q && safe mid d q && safe high d q

def oscA := Form.sum [Form.prod [.num 2,.v 5,.v 19], Form.prod [.num 2,.v 2,.v 20]]
def oscB := Form.times (.num (-12)) (.v 22)
def oscD := Form.plus (.times (.num (-72)) (.v 23)) (.times (.num 216) (.v 24))

def tailA := addP jet_Q2_0 (negP oscA.code)
def tailB := addP jet_C_0 (negP oscB.code)
def tailD := addP jet_N_0 (negP oscD.code)

theorem testA : stable 19 Level.a tailA = true := by decide +kernel
theorem testB : stable 21 Level.b tailB = true := by decide +kernel

structure Blend where
  f : Level
  g : Level
  t : ℚ
  z : ℚ
  ht : t ≤ 0
  hz : z ≤ 0
  hf : f = low ∨ f = mid ∨ f = high
  hg : g = low ∨ g = mid ∨ g = high

namespace Blend

variable (b : Blend)

def cost (d : Level → ℤ) : ℚ := d b.f * b.t + d b.g * b.z

variable {u : Curve} {v : EndPlace u} {d : Level → ℤ} {m : ℕ} {q : CPoly}

theorem mono_bound (x : ℕ → Ser) {j : ℕ} (hj : j < 256^39)
    (h : ∀ i < 39, digit j i ≠ 0 → OrdGe v.o (x i) (b.cost fun f => f.wt i)) :
    OrdGe v.o (mono x j) (b.cost fun f => total f.wt j 39) := by
  rw [Slice.mono_short x hj]
  suffices hh : ∀ n ≤ 39, OrdGe v.o (∏ i ∈ Finset.range n, x i ^ digit j i)
      (b.cost fun f => total f.wt j n) from hh _ le_rfl
  intro n
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.prod_empty,cost,total,Int.cast_zero,zero_mul,zero_add]
    exact fun _ => OrdGe.of_eq v.law.one
  | succ n ih =>
    intro hn
    rw [Finset.prod_range_succ]
    by_cases he : digit j n = 0
    · simp only [cost,total,he,pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero]
      exact ih (by omega)
    convert v.law.ge_mul (ih (by omega)) (v.law.ge_pow (h n hn he) (digit j n)) using 1
    simp only [cost,total]
    push_cast
    ring

theorem eval_bound (x : ℕ → Ser)
    (h : ∀ i < 39, i < m ∨ 25 ≤ i → OrdGe v.o (x i) (b.cost fun f => f.wt i))
    (hc : stable m d q = true) : OrdGe v.o (eval x q) (b.cost d) := by
  simp only [stable,Bool.and_eq_true] at hc
  have hs (l : Level) (hl : l = low ∨ l = mid ∨ l = high) : safe l d q = true := by
    rcases hl with rfl|rfl|rfl
    · exact hc.1.1.2
    · exact hc.1.2
    · exact hc.2
  have hh (a : ℤ × ℕ) (ha : a ∈ q) : OrdGe v.o ((a.1:Ser)*mono x a.2) (b.cost d) := by
    have h₁ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (hs _ b.hf) _ ha)
    have h₂ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (hs _ b.hg) _ ha)
    have hm : a.2 < 256^39 := by simpa only [Nat.blt_eq] using h₁.1
    have h₃ : (total b.f.wt a.2 39:ℚ) ≤ d b.f := by exact_mod_cast of_decide_eq_true h₁.2
    have h₄ : (total b.g.wt a.2 39:ℚ) ≤ d b.g := by exact_mod_cast of_decide_eq_true h₂.2
    have hi (i : ℕ) (hi : i < 39) (hd : digit a.2 i ≠ 0) : i < m ∨ 25 ≤ i := by
      by_contra! h'
      have he := Nat.eq_of_beq_eq_true (List.all_eq_true.mp hc.1.1.1 (i-m)
        (List.mem_range.mpr (by omega)))
      rw [Nat.add_sub_of_le h'.1] at he
      exact hd (Nat.eq_zero_of_le_zero ((digit_le_orAll ha _).trans he.le))
    have hi' := b.mono_bound (v := v) x hm (fun i h' hd => h i h' (hi _ h' hd))
    have hz := v.law.ge_mul (v.mem.mp (intCast_mem v.reg a.1)) hi'
    rw [zero_add] at hz
    exact hz.mono (add_le_add (mul_le_mul_of_nonpos_right h₃ b.ht) (mul_le_mul_of_nonpos_right h₄ b.hz))
  clear hc hs
  induction q with
  | nil => rw [eval_nil]; exact OrdGe.zero _
  | cons a q ih =>
    rw [eval_cons]
    exact v.law.ge_add (hh a (by simp)) (ih fun x hx => hh x (List.mem_cons_of_mem _ hx))

end Blend

end

end QS.ClockCurve.Curve.Envelope
