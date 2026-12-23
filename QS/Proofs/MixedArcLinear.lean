module

public import QS.Proofs.MixedArcLeast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Differentiating a linear relation at the first nonzero order, and elimination by cofactors. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K]

variable {p : Germ K} {r : ℚ} {z j w : K} {A B C D E F H P Q R S T U : K}

structure LinearFlow (p : Germ K) (r : ℚ) (z j w A B C D E F H : K) : Prop where
  first : FirstTerm p r z j w
  dz : p.Err r (p.D z - (A*z+B*j+C*w))
  dj : p.Err r (p.D j - (D*z+E*j+F*w))
  dw : p.Err r (p.D w - H*w)

structure Constraint (p : Germ K) (r : ℚ) (z j w P Q R : K) : Prop where
  left : p.Reg P
  mid : p.Reg Q
  right : p.Reg R
  eq : p.Err r (P*z+Q*j+R*w)

private theorem small_product {x y : K} (hx : p.Van x) (hy : p.Term r y) :
    p.Err r (x*y) := by simpa only [zero_add] using hx.mul hy

theorem LinearFlow.next (h : LinearFlow p r z j w A B C D E F H)
    (hc : Constraint p r z j w P Q R) (hs : p.Reg S) (ht : p.Reg T) (hu : p.Reg U)
    (hl : p.Van (p.D P+P*A+Q*D-S))
    (hm : p.Van (p.D Q+P*B+Q*E-T))
    (hr : p.Van (p.D R+P*C+Q*F+R*H-U)) :
    Constraint p r z j w S T U := by
  have hd := hc.eq.deriv
  simp only [p.hd.add,p.hd.mul] at hd
  have he := ((hd.sub (h.dz.smul hc.left)).sub (h.dj.smul hc.mid)).sub (h.dw.smul hc.right)
  refine ⟨hs,ht,hu,?_⟩
  convert ((he.sub (small_product hl h.first.left)).sub (small_product hm h.first.right)).sub
    (small_product hr h.first.last) using 1
  ring

def determinant (a b c d e f g h i : K) := a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)

private theorem eliminate (h : Constraint p r z j w A B C)
    (k : Constraint p r z j w D E F) (l : Constraint p r z j w P Q R)
    (hu : p.v.Exact (determinant A B C D E F P Q R) 0)
    (hz : z ∈ p.F) : p.Err r z := by
  apply Germ.prod_eq _ hu hz
  have x := h.eq.smul ((k.mid.prod l.right).sub (k.right.prod l.mid))
  have y := k.eq.smul ((l.mid.prod h.right).sub (l.right.prod h.mid))
  have v := l.eq.smul ((h.mid.prod k.right).sub (h.right.prod k.mid))
  convert (x.add y).add v using 1
  unfold determinant
  ring

theorem Constraint.rotate (h : Constraint p r z j w A B C) : Constraint p r j w z B C A :=
  ⟨h.mid,h.right,h.left,by convert h.eq using 1; ring⟩

theorem FirstTerm.impossible (h0 : FirstTerm p r z j w) (h : Constraint p r z j w A B C)
    (k : Constraint p r z j w D E F) (l : Constraint p r z j w P Q R)
    (hu : p.v.Exact (determinant A B C D E F P Q R) 0) : False := by
  apply h0.nonzero (eliminate h k l hu h0.left.mem)
  · apply eliminate h.rotate k.rotate l.rotate _ h0.right.mem
    convert hu using 1
    unfold determinant
    ring
  · apply eliminate h.rotate.rotate k.rotate.rotate l.rotate.rotate _ h0.last.mem
    convert hu using 1
    unfold determinant
    ring

end
end QS.RankMixed.MixedArc
