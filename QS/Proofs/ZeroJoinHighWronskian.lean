module

public import QS.Proofs.ZeroJoinHighSlow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The four triangular rows of the Wronskian calculation. We allow a nonconstant
factor i multiplying the time derivative, and a nonconstant output
multiplier j. Their derivatives drop out of the final two by two minor. -/

@[expose] public section
namespace QS.Meridian.High

variable {K : Type} [Field K]

namespace Row

def advance (D : K →+ K) (i G : K) (l : Row K) : Row K where
  s := i*D l.s
  w := i*(D l.w + G*l.s)
  u := i*(D l.u + l.s)
  r := i*(D l.r + l.w + G*l.u)

def pivot (q l k : Row K) :=
  (q.u*l.w-l.u*q.w)*(q.u*k.r-k.u*q.r) - (q.u*l.r-l.u*q.r)*(q.u*k.w-k.u*q.w)

variable (D : K →+ K) (hd : ∀ a b, D (a*b) = D a*b+a*D b) (i G : K)

include hd in
theorem column_w (q : Row K) (h : q.w = G*q.u) :
    (advance D i G q).w = G*(advance D i G q).u + i*(D G*q.u) := by
  simp only [advance,h,hd]
  ring

theorem column_r (q : Row K) (h : q.w = G*q.u) (hr : q.r = 0) :
    (advance D i G q).r = i*(G*q.u+G*q.u) := by
  simp only [advance,h,hr,map_zero,zero_add]

include hd

theorem pivot_calc (q l k : Row K) (hq : q.w = G*q.u) (hr : q.r = 0)
    (hl : l.w = G*l.u + i*(D G*q.u)) (hl' : l.r = i*(G*q.u+G*q.u))
    (hk : k = advance D i G l) :
    pivot q l k = i^3 * q.u^4 * (3*(D G)^2 - 2*G*D (D G)) := by
  rw [hk,pivot,hq,hr,hl,hl']
  simp only [advance,hl,hl',map_add,hd]
  ring

theorem wronskian {j : K} (hi : i ≠ 0) (hj : j ≠ 0) (q l k : Row K)
    (hq : q = advance D i G (initial j 0))
    (hl : l = advance D i G q) (hk : k = advance D i G l)
    (hp : pivot q l k = 0) : 3*(D G)^2 - 2*G*D (D G) = 0 := by
  have hu : q.u = i*j := by simp [hq,advance,initial]
  have hw : q.w = G*q.u := by rw [hu,hq]; simp [advance,initial]; ring
  have hr : q.r = 0 := by simp [hq,advance,initial]
  have h := pivot_calc D hd i G q l k hw hr (hl.symm ▸ column_w D hd i G q hw)
    (hl.symm ▸ column_r D i G q hw hr) hk
  rw [h,hu] at hp
  exact (mul_eq_zero.mp hp).resolve_left
    (mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ (mul_ne_zero hi hj)))

end Row
end QS.Meridian.High
