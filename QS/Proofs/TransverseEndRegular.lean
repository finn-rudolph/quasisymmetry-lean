module

public import QS.Data.TransverseEndCool
public import QS.Proofs.TransverseEndDominant
public import QS.Proofs.TransverseEndSub
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Bounded tilt and speed with spin at most linear. A single weak coefficient at weight one suffices above the half-power boundary. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

structure DecayRange (z : Jet F) (s : Scale o z.K E) (J : F)
    (b : ℚ) (X Y : E) : Prop where
  K : s.Top z.K 2 1
  data : EndJet z s J b Y
  tilt : s.Top z.X b X
  above : -1 < b
  nonpos : b ≤ 0
  nz : X ≠ 0 ∨ Y ≠ 0

private theorem killed4 (s : Scale o z.K E) (t : 72*s.real (z.c.higher 4 0) = 0) :
    z.c.higher 4 0 = 0 := by
  apply s.real.injective
  rw [map_zero]
  linear_combination t/72

namespace DecayRange

variable (w : DecayRange z s J b X Y)
include w

theorem pair (t : s.Top z.T c T) :
    PairTop z s z.X z.p z.T 2 b b b c X Y (X+Y) T :=
  w.data.pair w.K w.tilt (w.data.plusInf w.K w.tilt) t

theorem rTop : s.Top z.T (2*b+2) (X*((b:E)*Y-X)/2) := by
  have p := w.data.spinTop w.K w.tilt le_rfl (by linarith [w.above])
  rw [if_pos rfl,← two_mul] at p
  exact p

theorem low (v : s.Top z.T c 0) (e : 2*b+2 = c) :
    Y ≠ 0 ∧ (X = 0 ∨ X = (b:E)*Y) := by
  have p := (w.rTop.change e).unique v
  have f := (mul_eq_zero.mp ((div_eq_zero_iff.mp p).resolve_right two_ne_zero)).imp_right
    fun h => (sub_eq_zero.mp h).symm
  refine ⟨?_,f⟩
  intro n
  apply w.nz.resolve_right (not_not.mpr n)
  exact f.elim id (fun h => by rw [h,n,mul_zero])

theorem base (h : Correct z) (l : -(1/2:ℚ) < b) :
    Y ≠ 0 ∧ (X = 0 ∨ X = (b:E)*Y) :=
  w.low (w.data.matched h w.K (Or.inl ⟨rfl,l⟩) w.tilt).1 rfl

omit w
private theorem fixed (w : DecayRange z s J 0 X Y) (h : Correct z) (t : s.Top z.T 1 T) :
    False := by
  obtain ⟨n,f⟩ := w.base h (by norm_num)
  have x : X = 0 := by simpa using f
  subst X
  have d := w.pair t
  rw [zero_add] at d
  have v := edge_NondecayC h.C d
  have e : T = 0 := by
    by_contra r
    exact mul_ne_zero (mul_ne_zero (by norm_num) r) (pow_ne_zero _ n) v
  have m := (mul_eq_zero.mp (edge_NondecayN h.N d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  rw [e] at m
  norm_num at m

private theorem warmRegular (w : DecayRange z s J b ((b:E)*Y) Y) (h : Correct z)
    (p : -(1/2:ℚ)<b) (l : b<0) (t : s.Top z.T 1 T) (n : Y ≠ 0) : False := by
  have f := killed4 s (edge_WarmTopM p l h.M (w.pair t))
  have d : PairTop z s z.X z.p z.T 2 b b b 1 (Y*(b:E)) Y (Y*((b:E)+1)) T :=
    w.data.pair w.K (w.tilt.trans (mul_comm _ _)) ((w.data.plusInf w.K w.tilt).trans (by ring)) t
  have q := (mul_eq_zero.mp (edge_WarmRegularQ p l h.Q d)).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ n)) (Rat.cast_ne_zero.mpr l.ne))
  have m := (mul_eq_zero.mp (edge_WarmRegularM p l f h.M d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  have r := (mul_eq_zero.mp (edge_WarmRegularN p l f h.N d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  have a := sub_R (B := (b:E)) (U := T^2) (D := s.real z.c.e) (H := s.real (z.c.higher 2 2))
    q (by linear_combination m) (by linear_combination r)
  apply sub_bad p l.ne a
  by_cases nt : T = 0
  · exact Or.inl (by rw [nt];ring)
  have c := (mul_eq_zero.mp (edge_WarmRegularC p l h.C d)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) nt) (pow_ne_zero _ n))
  exact Or.inr (by linear_combination c-3*(b:E)*q)

include w
theorem warm (h : Correct z) (p : -(1/2:ℚ)<b) (t : s.Top z.T 1 T) : False := by
  rcases w.nonpos.eq_or_lt with e|l
  · subst b
    exact w.fixed h t
  obtain ⟨n,v⟩ := w.base h p
  rcases v with e|e
  · subst X
    have d := w.pair t
    rw [zero_add] at d
    have q := (mul_eq_zero.mp (edge_WarmZeroQ p l h.Q d)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ n)) (Rat.cast_ne_zero.mpr l.ne))
    have k : T ≠ 0 := by intro r;rw [r] at q;norm_num at q
    have c := (mul_eq_zero.mp (edge_WarmZeroC p l h.C d)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) k) (pow_ne_zero _ n))
    have f : 3*(b:E)+9=0 := by linear_combination c-4*(b:E)*q
    have m : 3*b+9=0 := by exact_mod_cast f
    linarith
  subst X
  exact w.warmRegular h p l t n

omit w
private theorem half (w : DecayRange z s J (-1/2) X Y) (h : Correct z)
    (t : s.Top z.T 1 0) : False := by
  obtain ⟨n,v⟩ := w.low t (by norm_num)
  have f := killed4 s (edge_HalfTopM h.M (w.pair t))
  rcases v with e|e
  · subst X
    have d := w.pair t
    rw [zero_add] at d
    have q := edge_HalfZeroQ h.Q d
    exact pow_ne_zero 2 n (by linear_combination -q)
  have d : PairTop z s z.X z.p z.T 2 (-1/2) (-1/2) (-1/2) 1 (-Y/2) Y (Y/2) 0 :=
    w.data.pair w.K (w.tilt.trans (by rw [e];push_cast;ring))
      ((w.data.plusInf w.K w.tilt).trans (by rw [e];push_cast;ring)) t
  have q : s.real z.c.e=6 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 n)
    linear_combination -4*edge_HalfRegularQ h.Q d
  have c := edge_HalfRegularC h.C d
  have m := edge_HalfRegularM f h.M d
  rw [q] at c m
  apply pow_ne_zero 2 n
  linear_combination (m+3*Y^2*c/4)/36

include w
theorem cool (h : Correct z) (l : b ≤ -(1/2:ℚ)) (t : s.Top z.T (2*b+2) 0) : False := by
  rcases l.eq_or_lt with e|r
  · subst b
    rw [show -(1/2:ℚ) = -1/2 by norm_num] at w t
    exact w.half h (t.change (by norm_num))
  obtain ⟨n,v⟩ := w.low t rfl
  have p := w.above
  have f := killed4 s (edge_CoolTopM p r h.M (w.pair t))
  have c := edge_CoolCommonC p r h.C (w.pair t)
  have nb : (b:E) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  rcases v with e|e
  · subst X
    have d := w.pair t
    rw [zero_add] at d
    have q := edge_CoolZeroQ p r h.Q d
    exact mul_ne_zero (pow_ne_zero 2 n) nb (by linear_combination q/2)
  have d : PairTop z s z.X z.p z.T 2 b b b (2*b+2) (Y*(b:E)) Y (Y*((b:E)+1)) 0 :=
    w.data.pair w.K (w.tilt.trans (by rw [e];ring))
      ((w.data.plusInf w.K w.tilt).trans (by rw [e];ring)) t
  have q := (mul_eq_zero.mp (edge_CoolRegularQ p r h.Q d)).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ n)) nb)
  have m := (mul_eq_zero.mp (edge_CoolRegularM p r f h.M d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  have g : ((b:E)+1)*(2*(b:E)+3)=0 := by
    linear_combination ((b:E)^2*c+(-3*(b:E)*s.real z.c.e+8*(b:E)+6)*q-m)/12
  exact mul_ne_zero (by exact_mod_cast (show b+1 ≠ 0 by linarith))
    (by exact_mod_cast (show 2*b+3 ≠ 0 by linarith)) g

end DecayRange

end

end QS.RankTransverse.V
