module

public import QS.Lib.LargeTiltEndpointUnique
public import QS.Lib.LargeTiltSeriesJet
import QS.Lib.CertDeriv
import Mathlib.Tactic.Ring

/-!
Apply the checked polynomial substitution on the original chart, with
two scalar relations on the result. In particular neither sign of j is
specialized, and the substitution does not invert a profile polynomial.
-/

@[expose] public section

namespace QS.LargeTilt.Endpoint

open Cert ActiveClock ActiveClock.Packed Series

noncomputable section

variable {K : Type} [Field K] {r : Seed K}

def Seed.vars (r : Seed K) : ℕ → K
  | 0 => r.A
  | 1 => r.B
  | 2 => r.T
  | 3 => r.W
  | 4 => r.Y
  | 5 => r.d
  | 6 => r.j
  | _ => r.h

/-- Replace a factor xᵢ xⱼ by k when both factors occur. -/
def pair (i j : ℕ) (k : ℤ) (t : ℤ × ℕ) : ℤ × ℕ :=
  let m := t.2 - 256^i
  bif Nat.beq (digit t.2 i) 0 || Nat.beq (digit m j) 0 then t
  else (t.1 * k, m - 256^j)

theorem pair_spec (x : ℕ → K) (i j : ℕ) (k : ℤ) (h : x i * x j = k) (t : ℤ × ℕ) :
    eval x [pair i j k t] = eval x [t] := by
  by_cases a : digit t.2 i = 0
  · simp [pair,a]
  by_cases b : digit (t.2 - 256^i) j = 0
  · simp [pair,b]
  have ha := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp a)
  have hb := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp b)
  simp only [pair,ha,hb,Bool.false_or,Bool.cond_false,eval_cons,eval_nil,add_zero]
  rw [mono_sub_unit x a,mono_sub_unit x b,Int.cast_mul,← h]
  ring

/-- In a chart row the power of j is at most four, of d at most two.
The evaluation lemma holds unconditionally in the degrees. -/
def reduceTerm (t : ℤ × ℕ) :=
  pair 6 6 (-1) (pair 6 6 (-1) (pair 5 4 (-12) (pair 5 4 (-12) t)))

def reduce : CPoly → CPoly :=
  List.rec (motive := fun _ => CPoly) [] fun t _ p => addP [reduceTerm t] p

theorem reduce_spec (g : Valid r) (p : CPoly) :
    eval r.vars (reduce p) = eval r.vars p := by
  have hj : r.vars 6 * r.vars 6 = ((-1 : ℤ) : K) := by
    simpa only [Seed.vars,pow_two,Int.cast_neg,Int.cast_one] using g.sign
  have hd : r.vars 5 * r.vars 4 = ((-12 : ℤ) : K) := by
    simpa only [Seed.vars,Int.cast_neg,Int.cast_ofNat] using g.profile
  induction p with
  | nil => rfl
  | cons t p ih =>
    change eval _ (addP [reduceTerm t] (reduce p)) = _
    rw [eval_addP,ih,reduceTerm,pair_spec _ _ _ _ hj,pair_spec _ _ _ _ hj,
      pair_spec _ _ _ _ hd,pair_spec _ _ _ _ hd,eval_cons,eval_nil,add_zero,eval_cons]

def normal (p : Packed) : Packed := ⟨reduce p.terms,p.ok⟩

theorem normal_spec (g : Valid r) {p : Packed} {a : K} (h : Gives r.vars p a) :
    Gives r.vars (normal p) a := by
  intro hp
  exact (reduce_spec g p.terms).trans (h hp)

end
end QS.LargeTilt.Endpoint
