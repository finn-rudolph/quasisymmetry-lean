module

public import QS.Lib.ParticularPlaceSubstitute
public import QS.Lib.RowLiftAltLaurent
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Clearing monomial denominators in the spin test. A rule replaces the d-th power of slot i by
A/B, optionally eliminating the reciprocal in j. A common shift of the exponent clears all
negative powers and permits the parity test on each term. Only the implication from zero to
zero is used. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Pull

open Cert Formula Face

noncomputable section

structure Move where
  i : ℕ
  j : ℕ
  d : ℕ
  shift : ℕ
  top : ℕ
  A : Formula
  B : Formula

namespace Move

def order (b : Move) (m : ℕ) :=
  (digit m b.i + b.shift - digit m b.j) / b.d

def code (b : Move) (m : ℕ) :=
  m - digit m b.i * 256^b.i - digit m b.j * 256^b.j

def part (b : Move) (m : ℕ) :=
  mul (power b.A (b.order m)) (power b.B (b.top - b.order m))

def ok (b : Move) (m : ℕ) :=
  decide (b.i ≠ b.j ∧ digit m b.i + b.shift = digit m b.j + b.d * b.order m ∧
    b.order m ≤ b.top) && (b.part m).safe && noCarry (b.code m) (orAll (b.part m).poly)

def act (b : Move) (p : CPoly) : CPoly :=
  sumAll (p.map fun e => mulP [(e.1,b.code e.2)] (b.part e.2).poly)

def Good (u : ℕ → ℂ) (b : Move) : Prop :=
  u b.i ^ b.d * b.B.val u = b.A.val u ∧ u b.i * u b.j = 1

variable {b : Move} {u : ℕ → ℂ} {m : ℕ}

theorem split (hu : b.i ≠ b.j) :
    mono u m = mono u (b.code m) * u b.j ^ digit m b.j * u b.i ^ digit m b.i := by
  obtain ⟨h,h'⟩ := RowLiftAlt.mono_sub_units u (j := b.i) _ m le_rfl
  rw [h]
  obtain ⟨hh,_⟩ := RowLiftAlt.mono_sub_units u (j := b.j) _ _ (h' b.j hu.symm).ge
  rw [hh]
  rfl

theorem single (h : Good u b) (ho : b.ok m = true) (c : ℤ) :
    eval u (mulP [(c,b.code m)] (b.part m).poly) =
    (u b.i^b.shift * b.B.val u ^ b.top) * (c * mono u m) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨⟨⟨hij,hp,hq⟩,hs⟩,hm⟩ := ho
  rw [eval_mulP _ _ _ (by simpa [orAll] using hm),eval_poly _ hs,eval_cons,eval_nil,add_zero,
    part,val,val_power,val_power,← h.1,mul_pow,← pow_mul]
  have hx : u b.i ^ (b.d*b.order m) = u b.i ^ digit m b.i * u b.i ^ b.shift * u b.j ^ digit m b.j := by
    rw [← pow_add,hp,pow_add,mul_right_comm,← mul_pow,h.2,one_pow,one_mul]
  rw [hx,split (u := u) (m := m) hij]
  have ht := pow_add (b.B.val u) (b.order m) (b.top-b.order m)
  rw [Nat.add_sub_of_le hq] at ht
  rw [ht]
  ring

theorem sound (h : Good u b) {p : CPoly} (ho : p.all (fun e => b.ok e.2) = true) :
    eval u (b.act p) = (u b.i^b.shift * b.B.val u ^ b.top) * eval u p := by
  rw [act,eval_sumAll]
  induction p with
  | nil => simp
  | cons e p ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ho
    rw [List.map_cons,sumEval_cons,ih ho.2,single h ho.1,eval_cons _ e p,mul_add]

end Move

def checked : List Move → CPoly → Bool
  | [],_ => true
  | b::l,p => p.all (fun e => b.ok e.2) && checked l (b.act p)

def applyAll : List Move → CPoly → CPoly
  | [],p => p
  | b::l,p => applyAll l (b.act p)

theorem reduce_zero {u : ℕ → ℂ} {l : List Move} {p : CPoly} (h : ∀ b ∈ l, Move.Good u b)
    (hc : checked l p = true) (he : eval u p = 0) : eval u (applyAll l p) = 0 := by
  induction l generalizing p with
  | nil => exact he
  | cons b l ih =>
    rw [checked,Bool.and_eq_true] at hc
    exact ih (fun c h' => h c (List.mem_cons_of_mem _ h')) hc.2
      (by rw [Move.sound (h b (by simp)) hc.1,he,mul_zero])

end
end QS.PressurePlace.LiftJet.Spin.Pull
