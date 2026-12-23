module

public import QS.Proofs.TransverseEndDet
public import QS.Data.TransverseEndHighN
public import QS.Proofs.TransverseEndRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The exceptional outer exponent is quadratic and the leading N equation is incompatible with Q and C. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

private theorem LargeSign.noTwo (w : LargeSign z s J I L 2 2 Y) (h : Correct z) : False := by
  obtain ⟨T,v⟩ := w.lastInf h (by norm_num)
  have q := edge_InfLastSQ (by norm_num) h.Q (w.atInf v) w.data.flow w.top w.sq
  have c := edge_InfLastSC (by norm_num) h.C (w.atInf v) w.data.flow w.top w.sq
  push_cast at q c
  have v' := v.change (show (2:ℚ)-2=0 by norm_num)
  have x : s.Top z.X 2 (2*Y) := w.tilt.trans (by push_cast;ring)
  have p := (w.data.plusInf w.K x).trans (show 2*Y+Y=3*Y by ring)
  have t : s.Top z.T 2 (-3*L*Y) := by
    have a := (w.top.times (p.sub (v'.raise (by norm_num : (0:ℚ)<2)))).neg
    have e : -(I*(z.p-z.minus I)) = z.T := by
      rw [Jet.minus]
      linear_combination -z.T*w.sq
    rw [e] at a
    exact a.trans (by ring)
  have d := edge_TwoN h.N (w.data.signed_pair w.K w.mem x p v') (w.data.pair w.K x p t)
    w.data.flow w.top w.sq w.image
  have Q := (mul_eq_zero.mp q).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ w.nz)) (by norm_num))
  have C := (mul_eq_zero.mp c).resolve_left (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) w.toSignAt.ne) (pow_ne_zero _ w.nz)) (by norm_num))
  have N := (mul_eq_zero.mp d).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ w.nz))
  have r : T*Y = 5/96 := by linear_combination (C-6*Q)/1152
  have e : s.real z.c.e = -31/4 := by linear_combination (Q-144*r)/2
  rw [show 223416*T*Y=223416*(T*Y) by ring,r,e] at N
  norm_num at N

theorem Growing.exponent (w : Growing z s J b Y) (h : Correct z) (j : J^2 = -1) :
    b = 1 := by
  rcases lt_trichotomy b 1 with l|l|l
  · exact (w.notSub h l).elim
  · exact l
  obtain ⟨I,L,r⟩ := w.data.largeInf h w.K w.nz l w.tilt j
  have e := r.onlyTwo h l
  subst b
  exact (r.noTwo h).elim

theorem EndJet.growing (d : EndJet z s J b Y) (h : Correct z) (hk : s.Top z.K 2 1)
    (n : Y ≠ 0) (x : ¬ OrdGe o z.X 0) : Growing z s J b Y := by
  obtain ⟨a,X,p,m,t⟩ := s.pole x
  obtain ⟨e,r,_⟩ := d.large h hk n (Or.inl ⟨rfl,by linarith⟩) p t m
  subst a X
  exact ⟨d,hk,p,n,t⟩

theorem EndJet.linear (d : EndJet z s J b Y) (h : Correct z) (hk : s.Top z.K 2 1)
    (n : Y ≠ 0) (x : ¬ OrdGe o z.X 0) (j : J^2 = -1) : Growing z s J 1 Y := by
  have w := d.growing h hk n x
  rwa [w.exponent h j] at w

end

end QS.RankTransverse.V
