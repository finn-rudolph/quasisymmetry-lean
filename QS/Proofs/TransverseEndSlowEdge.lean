module

public import QS.Proofs.TransverseEndDominant
public import QS.Data.TransverseEndSlowLimits
public import QS.Proofs.TransverseEndZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! In the repeated-residue case the two dominant tests first bound V. The remaining possible pole of S is eliminated at the next weight. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

theorem EndJet.slowS_mem (d : EndJet z s J b Y) (l : SignAt z s J I L) :
    z.slowS I ∈ z.curve J := by
  apply sub_mem d.X (mul_mem l.mem _)
  rw [show z.r = z.K⁻¹ from mul_left_cancel₀ (left_ne_zero_of_mul_eq_one d.flow.unit)
    (d.flow.unit.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one d.flow.unit)).symm)]
  exact inv_mem (IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states]))

theorem EndJet.slowV_top (d : EndJet z s J b Y) (l : SignAt z s J I L)
    (x : s.Top (z.slowS I) b X) : s.Top (z.slowV I) (2*b) ((b:E)*Y*X-X^2) := by
  have t := (d.diff (d.slowS_mem l) x).sub ((x.pow 2).change (by push_cast;ring))
  rw [d.flow.dSlowS l.sq,add_sub_cancel_left,← two_mul] at t
  exact t

structure SlowBound (z : Jet F) (s : Scale o z.K E) (J I : F) (L : E)
    (b : ℚ) (X Y : E) : Prop extends SignAt z s J I L where
  data : EndJet z s J b Y
  K : s.Top z.K (-2) 1
  tilt : s.Top (z.slowS I) b X
  pos : 0 < b
  upper : b < 2
  nz : X ≠ 0 ∨ Y ≠ 0

namespace SlowBound

variable (w : SlowBound z s J I L b X Y)
include w

theorem pair (v : s.Top (z.slowV I) c T) :
    PairTop z s (z.slowS I) z.slowL (z.slowV I) (-2) b b b c X Y (-Y) T := by
  have u : z.slowV I ∈ z.curve J := by
    rw [show z.slowV I = z.D (z.slowS I)-(z.slowS I)^2 by rw [w.data.flow.dSlowS w.sq,add_sub_cancel_left]]
    have m := w.data.slowS_mem w.toSignAt
    exact sub_mem (w.data.closed _ m) (pow_mem m 2)
  exact ⟨w.K,w.K.recip w.data.flow.unit,w.tilt,w.data.jets (sub_mem w.data.p w.data.X)
    (w.data.speedZero w.K),w.data.jets u v⟩

theorem cancelLead (h : Correct z) : (b:E)*Y*X-X^2 = 0 := by
  by_contra n
  have nx : X ≠ 0 := by intro e;apply n;rw [e];ring
  have d := w.pair (w.data.slowV_top w.toSignAt w.tilt)
  have q := (mul_eq_zero.mp (edge_SlowMaxSlowQ w.pos w.upper h d w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) w.toSignAt.ne) n)
  have r := (mul_eq_zero.mp (edge_SlowMaxSlowC w.pos w.upper h d w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) w.toSignAt.ne) n) nx)
  apply pow_ne_zero 2 nx
  linear_combination (2*r-31*X*q)/29

theorem boundedV (h : Correct z) : ∃ T, s.Top (z.slowV I) 0 T := by
  have v := (w.data.slowV_top w.toSignAt w.tilt).trans (w.cancelLead h)
  rcases v.strict_or 0 with f|⟨c,Z,l,u,n,t⟩
  · exact f
  have d := w.pair t
  have q := (mul_eq_zero.mp (edge_SlowMidSlowQ w.pos w.upper l u h d w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) w.toSignAt.ne) n)
  have r := edge_SlowMidSlowC w.pos w.upper l u h d w.data.flow w.top w.sq
  have x : X = 0 := by
    by_contra m
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) w.toSignAt.ne) n) (pow_ne_zero _ m)) r
  exfalso
  rw [x,neg_zero,zero_add] at q
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (w.nz.resolve_left (not_not.mpr x))) (Rat.cast_ne_zero.mpr l.ne')) q

theorem vanishing (h : Correct z) (n : X ≠ 0) :
    z.c.I = 0 ∧ z.c.j = 0 ∧ s.Top (z.slowV I) 0 0 := by
  obtain ⟨T,t⟩ := w.boundedV h
  have d := w.pair t
  have q := (mul_eq_zero.mp (edge_SlowUnitSlowQ w.pos w.upper h d w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (by norm_num) n)
  have r := (mul_eq_zero.mp (edge_SlowUnitSlowC w.pos w.upper h d w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  have e : L*T=0 := by linear_combination (r-2*q)/21
  have l := (mul_eq_zero.mp e).resolve_left w.toSignAt.ne
  have m : s.real z.c.j + L*s.real (z.c.I^2) = 0 := by
    rw [map_pow]
    linear_combination q-e
  obtain ⟨j,i⟩ := s.real_sign w.image m
  exact ⟨by nlinarith,j,t.trans l⟩

theorem bottom (h : Correct z) (n : X ≠ 0) :
    z.c.I = 0 ∧ z.c.j = 0 ∧ ∃ T, s.Top (z.slowV I) (-b) T := by
  obtain ⟨i,j,m⟩ := w.vanishing h n
  refine ⟨i,j,?_⟩
  rcases m.strict_or (-b) with f|⟨c,Z,l,u,k,t⟩
  · exact f
  have q := (mul_eq_zero.mp (edge_SlowLowSlowQ w.pos w.upper l u i j h (w.pair t)
    w.data.flow w.top w.sq)).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) w.toSignAt.ne) k)
  have e : (b:E)*Y = X := by
    apply mul_right_cancel₀ n
    linear_combination w.cancelLead h
  have ny : Y ≠ 0 := by intro v;apply n;rw [← e,v,mul_zero]
  have f : ((b:E)-3*(c:E))*Y = 0 := by linear_combination e - q
  exact (mul_ne_zero (by exact_mod_cast (show b-3*c ≠ 0 by linarith [w.pos])) ny f).elim

theorem vanish (h : Correct z) : X = 0 := by
  by_contra n
  obtain ⟨i,j,T,t⟩ := w.bottom h n
  have d := w.pair t
  have q := (mul_eq_zero.mp (edge_SlowBottomSlowQ w.pos w.upper i j h d w.data.flow w.top w.sq)).resolve_left
    (by norm_num)
  have r := (mul_eq_zero.mp (edge_SlowBottomSlowC w.pos w.upper i j h d w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  have m := (mul_eq_zero.mp (edge_SlowBottomSlowM w.pos w.upper i j h d w.data.flow w.top w.sq)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  have e : (b:E)*Y = X := by
    apply mul_right_cancel₀ n
    linear_combination w.cancelLead h
  rw [i,j,map_zero] at r
  have v : 8*L*T*X + 2*s.real z.c.e - 3 = 0 := by linear_combination q - 6*L*T*e
  have g : s.real z.c.e = 4/5 := by linear_combination (69*v-r)/90
  have l : L*T*X = 7/40 := by linear_combination (v-2*g)/8
  apply n
  linear_combination (10/207)*(L*m-(86*X*s.real z.c.e-408*X-240*Y*s.real z.c.e+675*Y)*w.image+
    (86*X-240*Y)*g+(1820*X-2760*Y)*l)

end SlowBound

end

end QS.RankTransverse.V
