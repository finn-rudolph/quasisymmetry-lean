module

public import QS.Proofs.PlaceSpinLiftSpinRank
public import QS.Proofs.PlaceSpinLiftInput
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Interpretation of J with z = 1/k and the original signed n. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

def args (e : ℕ → ℂ) (j t R P U : ℂ) (i : ℕ) :=
  if i = 8 then R else if i = 10 then P else if i = 11 then U else
  if i = 17 then 1/48 else if i = 18 then t else if i = 19 then j else e i

structure Data {F : IntermediateField ℂ ℂ⸨X⸩} {k : F} (h : Curve F k)
    (v : Valuation F ℤᵐ⁰) (x p Y : F) (e : ℕ → ℂ) (j t : ℂ) (b : Case) : Prop where
  rows : Local h v x p Y e
  hj : j^2 = -1
  ht : t ≠ 0
  hg : b.g ≠ 0 → b.g*t^2 = -1
  gap : e 27 = e 25 + (1/2+b.speed+j*e 26 + (1+4*b.speed)*t^2)
  tilt : HasLimit v x (j*e 2)
  speed : HasLimit v (p-x) (j*e 2*b.speed)
  spin : HasLimit v (k⁻¹*Y) t

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w f : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t R X P U : ℂ} {b : Case}

namespace Data

variable (l : Data h v x p Y e j t b)
include l

theorem zero : AtZero v k⁻¹ := ⟨l.rows.place,l.rows.nz,l.rows.sz⟩

theorem nj : j*e 2 ≠ 0 :=
  mul_ne_zero (show j ≠ 0 by intro h; have := l.hj; rw [h] at this; norm_num at this) l.rows.motion.nn

theorem legal (R P U : ℂ) : Legal (args e j t R P U) b.g :=
  ⟨l.rows.inv,by norm_num [args],l.hj,l.hg⟩

theorem parameters (R P U : ℂ) (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) :
    (params b.r i).val (args e j t R P U) = e i := by
  unfold params
  split
  · subst i
    simp only [Spin.gap,sc,sqF,val,(l.legal R P U).speed]
    norm_num [args]
    linear_combination -l.gap
  split
  · subst i; simp [sqF,val,args,l.rows.slot,sq]
  simp only [val,args]
  split_ifs <;> first | omega | rfl

theorem fit {a : F → Four ℂ → Prop} {S : Spec} {T V W : Formula} {q : ℕ → Formula}
    (act : Spec.Action h k⁻¹ S (args e j t R P U) a)
    (short : Spec.Short k⁻¹ a)
    (pars : ∀ i, (i = 2 ∨ i = 3 ∨ 25 ≤ i) → (q i).val (args e j t R P U) = e i)
    (hX : T.val (args e j t R P U) = X)
    (hP : V.val (args e j t R P U) = P)
    (hU : W.val (args e j t R P U) = U)
    (hx : a x ⟨j*e 2,0,0,j*e 2*X⟩)
    (hp : a (p-x) ⟨j*e 2*b.speed,0,0,j*e 2*(P-X)⟩)
    (hy : a (k⁻¹*Y) ⟨t,0,0,t*U⟩) :
    Model.Fit h x p Y (side S b.r T V W q) (args e j t R P U) e a := by
  refine ⟨l.rows.motion,act,short,pars,?_,?_,?_⟩
  all_goals
    simp only [side,pow_zero,one_mul,J.atC,J.val_prod,J.val_sum,hX,hP,hU,
      (l.legal R P U).speed,jn,val,Int.cast_zero,Int.cast_neg,Int.cast_one,neg_one_mul,
      ← sub_eq_add_neg]
  · exact hx
  · exact hp
  · exact hy

omit l in
theorem nonresonant {r : ℚ} (hr : Range b r) : 2 + b.speed*r ≠ 0 := by
  have hh := hr.2
  cases b <;> norm_num [Case.speed] <;> intro he
  · have hq : (2:ℚ) + -r = 0 := by exact_mod_cast he
    simp at hh; linarith
  · have hq : r = 3 := by exact_mod_cast (show (r:ℂ) = 3 by linear_combination -3*he/2)
    simp at hh; linarith
  · have hq : 7*r = 32 := by exact_mod_cast (show 7*(r:ℂ) = 32 by linear_combination -16*he)
    rcases hh with hh | ⟨_,hh⟩ <;> linarith

end Data
end
end QS.PressurePlace.LiftJet.Spin
