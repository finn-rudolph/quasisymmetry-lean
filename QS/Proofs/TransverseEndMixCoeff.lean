module

public import QS.Proofs.TransverseEndCScaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Read off coefficients of orders one through three from a vanishing mixed expansion. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J t : F} {l : ℚ} {Z : E} {p q : Cube}
variable {n m : ℤ}

namespace CWindow.Scaled

variable {w : CWindow z s J t l Z}

theorem coefficients (f : w.Scaled x n p A) (e : x = 0) (h : 2 < l) :
    p.b = 0 ∧ p.c = 0 ∧ (3 < l → p.d = 0) := by
  have d : s.Top (t^n*x-p.val w.cc.coef t) (-l) A := f
  rw [e,mul_zero,zero_sub] at d
  have r := d.neg
  rw [neg_neg] at r
  have i : p.a = 0 := w.cc.res.injective
    (by rw [map_zero];exact (p.top w.cc w.param).unique (r.raise (by linarith)))
  have m := ((w.cc.top p.c).times (w.param.pow 2)).change (b := -2) (by norm_num)
  have q := ((w.cc.top p.d).times (w.param.pow 3)).change (b := -3) (by norm_num)
  have r' := m.addLow q (by norm_num)
  have r'' := ((w.cc.top p.b).times w.param).addLow r' (by norm_num)
  simp only [Cube.val,i,map_zero,zero_add,add_assoc] at r
  have b := r''.unique (r.raise (by linarith))
  have h₁ : p.b = 0 := w.cc.res.injective (by rw [map_zero];exact (mul_eq_zero.mp b).resolve_right w.nz)
  rw [h₁,map_zero,zero_mul,zero_add] at r
  have c := r'.unique (r.raise (by linarith))
  have h₂ : p.c = 0 := w.cc.res.injective
    (by rw [map_zero];exact (mul_eq_zero.mp c).resolve_right (pow_ne_zero _ w.nz))
  refine ⟨h₁,h₂,fun g => ?_⟩
  rw [h₂,map_zero,zero_mul,zero_add] at r
  have a := q.unique (r.raise (by linarith))
  exact w.cc.res.injective (by rw [map_zero];exact (mul_eq_zero.mp a).resolve_right (pow_ne_zero _ w.nz))

end CWindow.Scaled

end

end QS.RankTransverse.V
