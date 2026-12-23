module

public import QS.Proofs.PlaceMixtureCoeff
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Division-free substitution of one linear equation. If U X = V,
multiplying each row by U to the necessary power allows X to be
replaced without ever assuming U ≠ 0. Only integer content and powers
of N (slot 3) may subsequently be cancelled. Used in the half-speed test. -/

@[expose] public section

namespace QS.PressurePlace.Pole.HalfSeries

open Cert LiftJet.Spin.Pull.Branch

noncomputable section

def pow (p : CPoly) : ℕ → CPoly
  | 0 => [(1,0)]
  | i+1 => mulP p (pow p i)

def safe (p : CPoly) : ℕ → Bool
  | 0 => true
  | i+1 => safe p i && noCarry (orAll p) (orAll (pow p i))

variable {p q : CPoly} {u : ℕ → ℂ} {i d : ℕ}

theorem eval_pow (h : safe p d = true) : eval u (pow p d) = eval u p ^ d := by
  induction d with
  | zero => simp [pow,mono_zero]
  | succ d ih =>
    rw [safe,Bool.and_eq_true] at h
    rw [pow,eval_mulP _ _ _ h.2,ih h.1,pow_succ']

def isLinear (i : ℕ) (p : CPoly) := p.all (fun e => decide (digit e.2 i ≤ 1))

theorem split (h : isLinear i p = true) (u : ℕ → ℂ) :
    eval u p = eval u (part i 1 p) * u i + eval u (part i 0 p) := by
  induction p with
  | nil => simp [part]
  | cons e p ih =>
    simp only [isLinear,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hh := (RowLiftAlt.mono_sub_units u (j := i) _ e.2 le_rfl).1
    rw [eval_cons,ih h.2]
    have ha := h.1
    interval_cases he : digit e.2 i
    · simp [part,strip,he]; ring
    simp only [part,he,ite_true,eval_cons,strip,show (1:ℕ) ≠ 0 by decide,ite_false]
    rw [hh,pow_one]
    ring

structure Pivot where
  i : ℕ
  A : CPoly
  B : CPoly

namespace Pivot

def make (i : ℕ) (p : CPoly) : Pivot := ⟨i,negP (part i 0 p),part i 1 p⟩

def good (u : ℕ → ℂ) (b : Pivot) := u b.i * eval u b.B = eval u b.A

theorem make_good (h : isLinear i p = true) (hp : eval u p = 0) : (make i p).good u := by
  rw [split h u] at hp
  change u i * eval u (part i 1 p) = eval u (negP (part i 0 p))
  rw [mul_comm,eval_negP]
  exact eq_neg_of_add_eq_zero_left hp

def top (b : Pivot) (q : CPoly) := q.foldr (fun (t : ℤ × ℕ) w => max w (digit t.2 b.i)) 0

def factor (b : Pivot) (d k : ℕ) := mulP (pow b.A k) (pow b.B (d-k))

def ok (b : Pivot) (d m : ℕ) :=
  let k := digit m b.i
  decide (k ≤ d) && safe b.A k && safe b.B (d-k) &&
    noCarry (orAll (pow b.A k)) (orAll (pow b.B (d-k))) &&
    noCarry (strip b.i m) (orAll (b.factor d k))

def term (b : Pivot) (d : ℕ) (e : ℤ × ℕ) :=
  mulP [(e.1,strip b.i e.2)] (b.factor d (digit e.2 b.i))

def raw (b : Pivot) (d : ℕ) (q : CPoly) := sumAll (q.map (b.term d))

variable {b : Pivot}

theorem term_eq (hb : b.good u) {e : ℤ × ℕ} (ht : b.ok d e.2 = true) :
    eval u (b.term d e) = eval u b.B ^ d * (e.1 * mono u e.2) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := ht
  rw [term,eval_mulP _ _ _ (by simpa [orAll] using h₄),factor,eval_mulP _ _ _ h₃,
    eval_pow h₁,eval_pow h₂,eval_cons,eval_nil,add_zero,← hb,mul_pow,
    (RowLiftAlt.mono_sub_units u (j := b.i) _ e.2 le_rfl).1]
  have hx := pow_add (eval u b.B) (digit e.2 b.i) (d-digit e.2 b.i)
  rw [Nat.add_sub_of_le h₀] at hx
  rw [hx,strip]
  ring

theorem raw_zero (hb : b.good u) (ht : q.all (fun e => b.ok d e.2) = true)
    (hq : eval u q = 0) : eval u (b.raw d q) = 0 := by
  suffices hh : eval u (b.raw d q) = eval u b.B ^ d * eval u q by rw [hh,hq,mul_zero]
  clear hq
  rw [raw,eval_sumAll]
  induction q with
  | nil => simp
  | cons e q ih =>
    rw [List.all_cons,Bool.and_eq_true] at ht
    rw [List.map_cons,sumEval_cons,term_eq hb ht.1,ih ht.2,eval_cons,mul_add]

end Pivot

def scale (p : CPoly) : ℕ × ℕ :=
  let c := p.foldr (fun (e : ℤ × ℕ) w => Nat.gcd e.1.natAbs w) 0
  let d := p.foldr (fun (e : ℤ × ℕ) w => min w (digit e.2 3)) (digit (p.headD (0,0)).2 3)
  (max 1 c,d)

def quotient (p : CPoly) :=
  let (k,d) := scale p
  p.map fun (e : ℤ × ℕ) => (e.1 / (k:ℤ),e.2-d*256^3)

def exactScale (p : CPoly) :=
  let (k,d) := scale p
  let q := quotient p
  decide (k ≠ 0 ∧ d < 256) && noCarry (d*256^3) (orAll q) &&
    decide (p = shiftP k (d*256^3) q)

theorem divide (hn : u 3 ≠ 0) (ht : exactScale p = true) (hp : eval u p = 0) :
    eval u (quotient p) = 0 := by
  simp only [exactScale,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hk,hd⟩,hc⟩,he⟩ := ht
  have hh : mono u ((scale p).2*256^3) = u 3 ^ (scale p).2 := by
    simpa [mono_zero] using (RowLiftAlt.mono_add_units u (i := 3) (scale p).2 0
      (by simpa [digit] using hd)).1
  have ha : eval u (mulP [((scale p).1,(scale p).2*256^3)] (quotient p)) = 0 := by
    rw [he] at hp
    exact hp
  rw [eval_mulP _ _ _ (by simpa [orAll] using hc),eval_cons,eval_nil,add_zero,hh] at ha
  exact (mul_eq_zero.mp ha).resolve_left (mul_ne_zero (by simp [hk]) (pow_ne_zero _ hn))

end
end QS.PressurePlace.Pole.HalfSeries
