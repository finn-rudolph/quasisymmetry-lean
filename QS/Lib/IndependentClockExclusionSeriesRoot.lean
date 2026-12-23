module

public import QS.Lib.IndependentClockExclusionSeriesLift
import QS.Lib.RowLiftAltLaurent
import Mathlib.Tactic.Ring

/-! Reduce κ² to −4 on the low digit of a packed polynomial.
All other slots, including the inverse of the clock rate, stay free. -/

@[expose] public section

namespace QS.ClockExclusion.Series

open ActiveClock Packed Cert

noncomputable section

def contractTerm (e : ℤ × ℕ) : Packed :=
  let n := digit e.2 0 / 2
  raw [(e.1 * (-4)^n, e.2 - 2*n)]

def contract (p : Packed) : Packed :=
  let r := collect (p.terms.map contractTerm)
  ⟨r.terms,p.ok && r.ok⟩

variable {K : Type*} [Field K] {y : ℕ → K}

theorem contractTerm_val (h : Kinematics y) (a : ℤ) (m : ℕ) :
    val y (contractTerm (a,m)) = (a:K)*mono y m := by
  let n := digit m 0 / 2
  have he := (RowLiftAlt.mono_sub_units y (j := 0) (2*n) m (by unfold n;omega)).1
  rw [pow_mul,h.root,pow_zero,mul_one] at he
  change eval y [(a*(-4)^n,m-2*n)] = _
  rw [eval_cons,eval_nil,add_zero,he]
  push_cast
  ring

theorem contract_val (h : Kinematics y) (p : Packed) :
    Gives y (contract p) (val y p) := by
  intro he
  have he' : (collect (p.terms.map contractTerm)).ok = true := (Bool.and_eq_true_iff.mp he).2
  change val y (collect (p.terms.map contractTerm)) = _
  rw [collect_val he',List.map_map]
  unfold val eval
  congr 1
  apply List.map_congr_left
  intro e _
  exact contractTerm_val h e.1 e.2

def reduce (p : Packed) (cs : List (ℕ × Packed)) := contract (p.substs cs)

theorem by_check (h : Kinematics y)
    {cs : List (ℕ × Packed)} (hc : ∀ c ∈ cs, Gives y c.2 (y c.1))
    {p q : Packed} (ht : check (reduce p cs) q = true)
    (hp : Gives y p 0) {a : K} (hq : Gives y q a) : a = 0 := by
  have he := check_eq y ht
  simp only [check,Bool.and_eq_true] at ht
  have h₁ : (p.substs cs).ok = true := (Bool.and_eq_true_iff.mp ht.1.1).1
  exact (hq ht.1.2).symm.trans <| he.symm.trans <| (contract_val h _ ht.1.1).trans <|
    (substs_val p hc h₁).trans (hp (substs_ok h₁))

end
end QS.ClockExclusion.Series
