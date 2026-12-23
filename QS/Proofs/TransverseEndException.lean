module

public import QS.Proofs.TransverseEndBilinear
public import QS.Data.TransverseEndMinor
public import QS.Proofs.TransverseEndMinorAlg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The small pole with tilt of the opposite sign. In this case G actually vanishes to order at least 3m. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

theorem ZeroFace.flip (w : ZeroFace z s J I L X X 0) :
    ZeroFace z s J (-I) (-L) X X 0 := by
  have u : s.Top (z.minus (-I)) 2 0 := by
    rw [minus_from_plus]
    exact w.plus.trans (by ring)
  refine ⟨w.toSignAt.minus,w.data,w.K,w.tilt,w.spin,u,by ring,?_⟩
  rcases w.branches with h|h
  · exact Or.inr (by rw [h];ring)
  exact Or.inl (by rw [h];ring)

namespace Opposite

variable (w : Opposite z s J I L a A)
include w

theorem shiftedTilt : ∃ U, s.Top (z.X-(-I)*z.r) a U ∧ (a:E)*U = 2*A := by
  have v := w.flip.shifted rfl
  have t : s.Top (z.minus (-I)) a A := by rw [minus_from_plus]; exact w.big
  rcases v.strict_or a with ⟨U,u⟩|⟨c,Z,l,h,n,x⟩
  · have b := w.toSignAt.minus.drift w.data w.K u w.lt
    have e := (b.change (show a+2+ -2=a by ring)).unique t
    exact ⟨U,u,by linear_combination 2*e+(a:E)*U*w.image⟩
  have u := w.toSignAt.minus.drift w.data w.K x h
  have f := u.le t (div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.mpr (show c ≠ 0 by linarith [w.pos]))
      (neg_ne_zero.mpr w.toSignAt.ne)) n) (neg_ne_zero.mpr (neg_ne_zero.mpr w.toSignAt.ne))) two_ne_zero)
  exfalso
  linarith

theorem adjusted : ∃ X, s.Top (z.K*z.X^2+z.r) a X ∧ (a:E)*X = -8*L*(A/2) := by
  obtain ⟨U,u,v⟩ := w.shiftedTilt
  have b := (w.K.mul w.tilt).change (show -(2:ℚ)+2=0 by ring)
  have e : (z.K*z.X-I)*(z.X-(-I)*z.r) = z.K*z.X^2+z.r := by
    linear_combination I*z.X*w.data.flow.unit-z.r*w.sq
  have g := (b.sub w.top).times u
  rw [e] at g
  exact ⟨_,g,by linear_combination -2*L*v⟩

set_option maxHeartbeats 900000 in -- eliminate the shifted tilt coefficient
theorem exception (h : Correct z) : a = 1 ∧ z.c.e = 0 ∧ ∃ Z, s.Top (z.minus I) (-4) Z := by
  obtain ⟨X,x,e⟩ := w.adjusted
  obtain ⟨i,j,T,t⟩ := w.second h x
  have d := w.paired t (by linarith [w.pos])
  have q := edge_MinorEndSQ w.pos w.lt i j h.Q d w.data.flow w.top w.sq x w.image
  have r := edge_MinorEndSC w.pos w.lt i j h.C d w.data.flow w.top w.sq x w.image
  have m := edge_MinorEndSM w.pos w.lt i j h.M d w.data.flow w.top w.sq x w.image
  rw [i,j,map_zero] at r m
  have n : -2*(A/2) ≠ 0 := mul_ne_zero (by norm_num) (div_ne_zero w.nz two_ne_zero)
  suffices l : a = 1 ∧ s.real z.c.e = 0 from
    ⟨l.1,s.real.injective (l.2.trans (map_zero s.real).symm),T,t⟩
  apply minor_exception a w.pos w.lt T _ w.toSignAt.ne
  · apply mul_left_cancel₀ n
    linear_combination (a:E)*q+(s.real z.c.e-2)*e
  · apply mul_left_cancel₀ n
    linear_combination (a:E)*r-5*(s.real z.c.e-2)*e
  · apply mul_left_cancel₀ n
    linear_combination (a:E)*m+35*(s.real z.c.e-2)*e

end Opposite

def SmallZero (z : Jet F) (o : F → ℚ) : Prop :=
  RegularZero z o ∨ (z.c.e = 0 ∧ OrdGe o z.G (3*(o z.K/2)))

theorem ZeroFace.smallZero (w : ZeroFace z s J I L L L 0) (h : Correct z) :
    SmallZero z o := by
  have l : s.Top (z.plus I) 2 0 := w.plus.trans (by ring)
  have op : ∀ {a A}, 0 < a → a < 2 → A ≠ 0 → s.Top (z.minus I) a A →
      s.Top (z.plus I) a 0 → SmallZero z o := by
    intro a A pa la n v t
    have e : Opposite z s J (-I) (-L) a A := by
      refine ⟨by simpa only [neg_neg] using w.flip,pa,la,n,?_,?_⟩
      · rw [plus_from_minus]; exact v
      rw [minus_from_plus]; exact t
    obtain ⟨rfl,g,Z,f⟩ := e.exception h
    right
    refine ⟨g,?_⟩
    rw [← z.split_G e.sq,(w.K.exactOrder one_ne_zero).2]
    convert (e.big.mul f).ge using 1
    ring
  rcases l.strict_or 0 with ⟨R,r⟩|⟨a,A,p,u,n,r⟩
  · rcases w.small.strict_or 0 with ⟨Z,q⟩|⟨a,A,p,u,n,q⟩
    · have g := (r.mul q).change (show (0:ℚ)+0=0 by ring)
      rw [z.split_G w.sq] at g
      exact Or.inl (w.regular g.zero_ge (w.bounded_shift rfl w.toSignAt.ne q))
    exact op p u n q (r.raise p)
  rcases s.split (z.minus I) a with ⟨Z,q⟩|⟨c,Z,v,m,q⟩
  · exact Or.inl ((show Minor z s J I L a A from ⟨w,p,u,n,r⟩).good h q)
  exact op (p.trans v) (q.lt w.small m) m q (r.raise v)

end

end QS.RankTransverse.V
