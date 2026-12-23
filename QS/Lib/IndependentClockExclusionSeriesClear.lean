module

public import QS.Lib.IndependentClockExclusionSeriesApply
public import QS.Lib.ParticularPlaceFormula
import QS.Lib.RowLiftAltLaurent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Clearing one inverse square by the factor κ² = −4. No
restriction on powers is needed for soundness. -/

@[expose] public section

namespace QS.ClockExclusion.Series

open ActiveClock Packed Cert PressurePlace

noncomputable section

def clearTerm (e : ℤ × ℕ) : Packed :=
  if 2 ≤ digit e.2 1 then raw [(e.1,e.2-2*256)] else raw [(-4*e.1,e.2)]

def clearInv (p : Packed) := collect (p.terms.map clearTerm)

def pack (f : Formula) : Packed := ⟨f.poly,f.safe⟩

def compare (p : Packed) (cs : List (ℕ × Packed)) (f : Formula) :=
  let r := reduce p cs
  r.ok && check (clearInv r) (times (Packed.const (-4)) (pack f))

variable {K : Type*} [Field K] {y : ℕ → K}

theorem clearTerm_val (h : Kinematics y) (a : ℤ) (m : ℕ) :
    val y (clearTerm (a,m)) = -4*((a:K)*mono y m) := by
  simp only [clearTerm,val,raw]
  split
  next he =>
    have hm := (RowLiftAlt.mono_sub_units y (j := 1) 2 m he).1
    have hh : (-4:K) * y 1^2 = 1 := by rw [← h.root,← mul_pow,h.k,one_pow]
    rw [pow_one] at hm
    rw [eval_cons,eval_nil,add_zero,hm]
    linear_combination -(a:K)*mono y (m-2*256)*hh
  rw [eval_cons,eval_nil,add_zero]
  push_cast
  ring

theorem clearInv_val (h : Kinematics y) (p : Packed) :
    Gives y (clearInv p) (-4 * val y p) := by
  intro he
  rw [clearInv,collect_val he,List.map_map,val,eval,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro e _
  exact clearTerm_val h e.1 e.2

theorem pack_val (f : Formula) : Gives y (pack f) (f.val y) :=
  fun he => Formula.eval_poly y (e := f) he

theorem by_compare [CharZero K] (h : Kinematics y)
    {cs : List (ℕ × Packed)} (hc : ∀ c ∈ cs, Gives y c.2 (y c.1))
    {p : Packed} {f : Formula} (ht : compare p cs f = true) (hp : Gives y p 0) :
    f.val y = 0 := by
  rw [compare,Bool.and_eq_true] at ht
  have he := check_eq y ht.2
  have h₁ : (p.substs cs).ok = true := (Bool.and_eq_true_iff.mp ht.1).1
  have hr : val y (reduce p cs) = 0 := (contract_val h _ ht.1).trans <|
    (substs_val p hc h₁).trans (hp (substs_ok h₁))
  have ht' := ht.2
  simp only [check,Bool.and_eq_true] at ht'
  rw [clearInv_val h _ ht'.1.1,hr,mul_zero,((num y (-4)).mul (pack_val f)) ht'.1.2] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)

end
end QS.ClockExclusion.Series
