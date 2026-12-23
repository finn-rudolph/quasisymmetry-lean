module

public import QS.Lib.ClockOrdinaryPoleEliminate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Project an equation to its two components with respect to the
imaginary residue r. The support checks exclude all oscillators. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole.Eliminate

open ActiveClock Cert Packed RowLift
open scoped ComplexConjugate

noncomputable section

def fixed : List ℕ := [2,3,4,5,6,25,26,27,28,29,30,31,32,33,34,35,36,37,38,40]

def supported (p : CPoly) := suppOk fixed 41 (orAll p)

def project (imag : Bool) (p : Packed) : Packed :=
  let t := partitionTerms ⟨1,[39],raw []⟩ p.terms
  ⟨if imag then t.2 else t.1, p.ok && supported t.1 && supported t.2⟩

structure Reality (z : ℕ → ℂ) : Prop where
  real : ∀ i ∈ fixed, conj (z i) = z i
  imaginary : conj (z 39) = -z 39
  nonzero : z 39 ≠ 0

variable {z : ℕ → ℂ} {p : Packed}

theorem Reality.eval_conj (h : Reality z) {l : CPoly} (hs : supported l = true) :
    conj (eval z l) = eval z l := by
  have hc : ∀ t ∈ l, conj (mono z t.2) = mono z t.2 := by
    intro t ht
    rw [mono_eq_prod z le_rfl,map_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [map_pow]
    by_cases hz : digit t.2 i = 0
    · rw [hz,pow_zero,pow_zero]
    have hn : digit (orAll l) i ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hz) (digit_le_orAll ht i))
    rw [h.real i (suppOk_spec hs i hn)]
  clear hs
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [eval_cons,map_add,map_mul,map_intCast,hc t List.mem_cons_self,
      ih (fun a ha => hc a (List.mem_cons_of_mem _ ha))]

theorem Root.project (hp : Root z p) (h : Reality z) (imag : Bool) :
    Root z (project imag p) := by
  let r : Rule := ⟨1,[39],raw []⟩
  let t := partitionTerms r p.terms
  intro ho
  have hh : (p.ok && supported t.1 && supported t.2) = true := ho
  simp only [Bool.and_eq_true_iff] at hh
  have he : eval z t.1 + z 39 * eval z t.2 = 0 := by
    have hu := (partition_sound r z p.terms).trans (hp hh.1.1)
    simpa only [r,Int.cast_one,one_mul,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one] using hu
  have hg := congrArg (starRingEnd ℂ) he
  rw [map_add,map_mul,map_zero,h.imaginary,h.eval_conj hh.1.2,h.eval_conj hh.2] at hg
  change eval z (if imag then t.2 else t.1) = 0
  cases imag
  · change eval z t.1 = 0
    linear_combination (he+hg)/2
  change eval z t.2 = 0
  apply mul_left_cancel₀ h.nonzero
  linear_combination (he-hg)/2

end

end QS.ClockCurve.Curve.OrdinaryPole.Eliminate
