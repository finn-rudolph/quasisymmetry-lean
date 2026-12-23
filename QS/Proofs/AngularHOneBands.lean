module

public import QS.Proofs.AlgFastBranchMScale
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Recover a normalized polynomial for one more weight of each input row. Only even powers of the
two curvature slots occur, so replace them by their squares before evaluating in the horizon. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Bands

open Cert RowLift PressurePlace Formula

noncomputable section

def q := High.low jet_Q2_0 High.q
def spin := High.low Symbols.angularRow High.c

def top (n : ℕ) (p : CPoly) := Weight.top Tests.weight (n+1) p
def lower (n : ℕ) (p : CPoly) := addP p (negP (top n p))

def sqMap : ℕ → Formula
  | 0 => MTest.sq (x 0)
  | 1 => MTest.sq (x 1)
  | i => x i

def compress (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) [] (fun t _ a =>
    (t.1,Nat.sub (Nat.sub t.2 (Nat.div (digit t.2 0) 2)) (Nat.mul 256 (Nat.div (digit t.2 1) 2))) :: a) p

def upper (n : ℕ) (p : CPoly) := compress (top n p)
def expand (n : ℕ) (p : CPoly) := Face.substitute sqMap 39 (upper n p)

def ok (n : ℕ) (p : CPoly) :=
  LowRow.fits n (lower n p) && suppOk Tests.cSlots 39 (orAll (lower n p)) &&
  MTest.homogeneous (n+1) (top n p) && (top n p).all (fun t => decide (t.2 < 256^39)) &&
  suppOk Tests.cSlots 39 (orAll (upper n p)) &&
  (upper n p).all (fun t => decide (t.2 < 256^39)) && (expand n p).safe &&
  decide ((expand n p).poly = top n p)

theorem q_ok : ok 1 q = true := by decide +kernel
theorem spin_ok : ok 2 spin = true := by decide +kernel
theorem inv_ok : ok 3 MTest.inv = true := by decide +kernel
theorem tilt_ok : ok 2 MTest.tilt = true := by decide +kernel

theorem depends {A : Type} [CommRing A] {a b : ℕ → A} {p : CPoly}
    (h : suppOk Tests.cSlots 39 (orAll p) = true)
    (e : ∀ i ∈ Tests.cSlots, a i = b i) : eval a p = eval b p := by
  have ht (t) (ht : t ∈ p) (i) (hi : digit t.2 i ≠ 0) := e i
    (suppOk_spec h i (ne_of_gt ((Nat.pos_of_ne_zero hi).trans_le (digit_le_orAll ht i))))
  clear h
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [eval_cons,eval_cons,ih (fun u hu => ht u (List.mem_cons_of_mem _ hu))]
    have hm : mono a t.2 = mono b t.2 := by
      refine Finset.prod_congr rfl ?_
      intro i _
      by_cases hi : digit t.2 i = 0
      · simp [hi]
      rw [ht t List.mem_cons_self i hi]
    rw [hm]

theorem mapEval {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (a : ℕ → A) (p : CPoly) :
    f (eval a p) = eval (fun i => f (a i)) p := by
  induction p with
  | nil => simp
  | cons t p ih => simp [eval_cons,ih,mono,map_prod]

end
end QS.ParticularAlg.Fast.Branch.Bands
