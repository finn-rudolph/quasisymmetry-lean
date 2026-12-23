module

public import QS.Proofs.TransverseEndTieLast
public import QS.Data.TransverseEndInterior
public import QS.Proofs.TransverseEndInteriorAlg
public import QS.Data.TransverseEndMeeting
public import QS.Data.TransverseEndMeetingRaw
public import QS.Proofs.TransverseEndThirdAlg
public import QS.Data.TransverseEndCornerAlg
public import QS.Proofs.TransverseInvEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two matched boundaries and the exceptional excess-spin tie at bounded infinity. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

/-- At matched powers the leading coefficient X*((b:E)*Y-X)/2 does not vanish.
The raw rows R₄₀ and R₄₂ are included in Correct.system. -/
structure Matching (z : Jet F) (s : Scale o z.K E) (J : F) (b : ℚ) (X Y : E) : Prop
    extends DecayRange z s J b X Y where
  h4 : z.c.higher 4 0 = 0
  h5 : z.c.higher 5 0 = 0
  first : X ≠ 0
  gap : (b:E)*Y-X ≠ 0

/-- Normalize amplitudes by X, using the same derivative bound in the
two raw equations. -/
theorem Matching.chart (w : Matching z s J b X Y) (l : b ≤ -1/2) (U : E) (u : X*U=Y)
    (c : ℚ) (cf : c=2*b+2) (T : E) (tc : T=X^2*((b:E)*U-1)/2) :
    (∃ B, Survey z s J B) ∧
    PairTop z s z.X z.p z.T 2 b b b c X (X*U) (X*(U+1)) T ∧
    PairTop z s z.X z.p z.adjust 2 b b b c X (X*U) (X*(U+1)) T := by
  have t : s.Top z.adjust c T := by
    have a := (w.K.recip w.data.flow.unit).divNum 2
    have g := w.rTop.sub (a.raise (by linarith [w.above] : -(2:ℚ) < 2*b+2))
    apply (g.change cf.symm).trans
    rw [tc,← u]
    ring
  have h : ∃ B, Survey z s J B := by
    rcases l.eq_or_lt with e|e
    · subst b
      exact ⟨Y,w.data,w.K,⟨X,w.tilt⟩,⟨T,t.change (by linarith)⟩,w.h4,w.h5⟩
    exact ⟨0,w.data.weaken e,w.K,⟨0,w.tilt.raise e⟩,⟨0,t.raise (by linarith)⟩,w.h4,w.h5⟩
  have p : PairTop z s z.X z.p z.T 2 b b b c X (X*U) (X*(U+1)) T := by
    rw [cf,tc,show X^2*((b:E)*U-1)/2=X*((b:E)*Y-X)/2 by rw [← u];ring,
      show X*(U+1)=X+Y by rw [← u];ring,u]
    exact w.pair w.rTop
  obtain ⟨B,m⟩ := h
  refine ⟨⟨B,m⟩,p,p.K,p.r,p.tilt,p.fst,?_⟩
  rw [u]
  exact w.data.jets m.wt0.mem t

/- The pure K term of N can interfere at this weight. Keep R40 and R42 instead. -/
set_option maxHeartbeats 1600000 in -- collect the four normalized edge equations
theorem Matching.third (w : Matching z s J (-2/3) X Y) (h : Correct z)
    (e : z.c.higher 2 2 = z.c.e/4) : False := by
  let U := Y/X
  obtain ⟨⟨B,p⟩,d,t⟩ := w.chart (by norm_num) U (mul_div_cancel₀ _ w.first)
    (2/3) (by norm_num) (X^2*(-2*U/3-1)/2) (by push_cast;ring)
  have q := (mul_eq_zero.mp (edge_ThirdQ h.Q d)).resolve_left (pow_ne_zero _ w.first)
  have m := (mul_eq_zero.mp (edge_ThirdM w.h4 w.h5 h.M d)).resolve_left (pow_ne_zero _ w.first)
  have r := (mul_eq_zero.mp (edge_ThirdR40 p h.system.row40 t)).resolve_left (pow_ne_zero _ w.first)
  have f := edge_ThirdR42 p h.system.row42 t
  apply thirdAlgebra U (s.real z.c.e) (s.real (z.c.higher 2 2)) (s.real (z.c.higher 3 2))
  · rw [e,map_div₀,map_ofNat]
  · linear_combination q
  · linear_combination m
  · linear_combination r
  linear_combination f

-- Normalize by X and expand N's leading coefficient in the residue field.
set_option maxHeartbeats 1800000 in
theorem Matching.inside (w : Matching z s J b X Y) (h : Correct z)
    (l : b < -(1/2:ℚ)) (e : z.c.higher 2 2 = z.c.e/4) : False := by
  by_cases ne : b = -2/3
  · subst b
    exact w.third h e
  let U := Y/X
  have eq : X*U = Y := mul_div_cancel₀ _ w.first
  have d : PairTop z s z.X z.p z.T 2 b b b (2*b + 2) X (X*U) (X*(U + 1))
      (X^2*(U*(b:E) - 1)/2) := by
    rw [show X*(U+1) = X+Y by rw [← eq];ring,
      show X^2*(U*(b:E) - 1)/2 = X*((b:E)*Y-X)/2 by rw [← eq];ring,eq]
    exact w.pair w.rTop
  have q := (mul_eq_zero.mp (edge_InteriorQ w.above l h.Q d)).resolve_left
    (pow_ne_zero _ w.first)
  have m := (mul_eq_zero.mp (edge_InteriorM w.above l w.h4 w.h5 h.M d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ w.first))
  have n := (mul_eq_zero.mp (edge_InteriorN w.above l w.h4 w.h5 ne h.N d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ w.first))
  simp only [e,map_div₀,map_ofNat] at m n
  exact interiorFalse U (s.real z.c.e) w.above l (by linear_combination q)
    (by linear_combination -m) (by linear_combination n)

set_option maxHeartbeats 5500000 in -- compare all six normalized corner coefficients
theorem Matching.corner (w : Matching z s J (-1/2) X Y) (h : Correct z) : False := by
  let U := Y/X
  have i : X*U=Y := mul_div_cancel₀ _ w.first
  obtain ⟨⟨B,p⟩,d,t⟩ := w.chart le_rfl U i 1 (by norm_num) (X^2*(-U/2-1)/2) (by push_cast;ring)
  have k : U+2 ≠ 0 := by
    intro e
    apply w.gap
    rw [← i]
    push_cast
    linear_combination -X*e/2
  have q := (mul_eq_zero.mp (edge_CornerQ h.Q d)).resolve_left (pow_ne_zero _ w.first)
  have c := edge_CornerC h.C d
  have m := (mul_eq_zero.mp (edge_CornerM w.h4 w.h5 h.M d)).resolve_left (pow_ne_zero _ w.first)
  have n := (mul_eq_zero.mp (edge_CornerN w.h4 w.h5 h.N d)).resolve_left (pow_ne_zero _ w.first)
  have r := (mul_eq_zero.mp (edge_CornerR40 p h.system.row40 t)).resolve_left (pow_ne_zero _ w.first)
  have f := edge_CornerR42 p h.system.row42 t
  apply cornerAlgebra (W := X^4) (e := s.real z.c.e)
    (h := s.real (z.c.higher 2 2)) (v := s.real (z.c.higher 3 2)) k
  · linear_combination q
  · linear_combination c
  · linear_combination m
  · linear_combination n
  · linear_combination r
  linear_combination f

theorem DecayRange.excluded (w : DecayRange z s J b X Y) (h : Correct z) : False := by
  rcases lt_or_ge (-(1/2:ℚ)) b with l|l
  · obtain ⟨Z,T,t⟩ := w.tie h l
    exact t.impossible h
  by_cases g : X*((b:E)*Y-X)/2 = 0
  · exact w.cool h l (w.rTop.trans g)
  have n : X ≠ 0 := by intro r;apply g;rw [r];ring
  have m : (b:E)*Y-X ≠ 0 := by intro r;apply g;rw [r];ring
  have k : 72*s.real (z.c.higher 4 0) = 0 := by
    rcases l.eq_or_lt with e|e
    · subst b
      rw [show -(1/2:ℚ) = -1/2 by norm_num] at w
      exact edge_HalfTopM h.M (w.pair (w.rTop.change (by norm_num)))
    exact edge_CoolTopM w.above e h.M (w.pair w.rTop)
  have f : z.c.higher 4 0 = 0 := by
    apply s.real.injective
    rw [map_zero]
    linear_combination k/72
  have t : Matching z s J b X Y := ⟨w,f,h.system.gauge.2.2.2.2.2.2 f,n,m⟩
  rcases l.eq_or_lt with e|e
  · subst b
    rw [show -(1/2:ℚ) = -1/2 by norm_num] at t
    exact t.corner h
  apply t.inside h e
  have r := edge_CoolCommonC w.above e h.C (w.pair w.rTop)
  apply s.real.injective
  rw [map_div₀,map_ofNat]
  linear_combination r/12

variable {u : F} {θ σ : ℚ}

theorem PlaceData.boundedLimit (p : PlaceData z o J u θ σ) (h : Correct z) (hk : o z.K < 0)
    (x : OrdGe o z.X 0) (y : OrdGe o (z.p-z.X) 0) :
    OrdGe o z.X (-o z.K/2) ∧ OrdGe o (z.p-z.X) (-o z.K/2) := by
  obtain ⟨E,f,c,s,Y,m,k,n,d⟩ := p.infinityScale hk
  rcases d.dominant n z.X (-1) with ⟨⟨A,t⟩,r⟩|⟨b,A,U,l,_,v,t,w,r⟩
  · have a := (div_le_iff₀ s.pos).mp r
    constructor
    · simpa only [neg_mul, mul_neg, neg_neg, mul_one, m] using t.ge
    exact Or.inr (by rw [p.speed_order hk.ne];linarith)
  obtain ⟨X,x0⟩ := s.coeffAtZero x
  obtain ⟨Z,y0⟩ := s.coeffAtZero y
  have a : b ≤ 0 := r.elim (fun i => i.symm ▸ (d.speedInf k).le y0 n) (fun i => t.le x0 i)
  exact (DecayRange.excluded (show DecayRange z s J b A U from ⟨k,w,t,l,a,v⟩) h).elim

end

end QS.RankTransverse.V
