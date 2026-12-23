module

public import QS.Lib.ClockRationalProjectionCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Complex projection in seven scalars. Both ends are represented in
the same slots g, t, H, D, R, c₁₂, nI₄, with the opposite chart swapping
the two roots. The denominator 36 clears both profile equations. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection.Nonreal

open ActiveClock Packed Cert

noncomputable section

def W := collect [sm (-17) (Packed.plus (v 0) (v 1)),const (-55),
  prod [const 12,v 4,v 0,v 1],sm 45 (v 3),sm 6 (v 4)]

def pp := sm 2 (collect [prod [const (-17),v 0,v 1],const 2,prod [const (-6),v 4,v 0,v 1],
  sm (-9) (v 3),W,prod [const 6,v 4,Packed.plus (v 0) (v 1)]])

def chart (i j : ℕ) : Change where
  allowed := [2,3,4,5,16,17,18,19,20]
  den := const 36
  deg := 16
  img
    | 2 => sm 36 (v i)
    | 3 => sm 36 (v j)
    | 4 => prod [const 36,v 4,v 0,v 1]
    | 5 => sm 36 (v 2)
    | 16 => sm 36 (v 5)
    | 17 => W
    | 18 => sm 36 (v 6)
    | 19 => pp
    | 20 => sm 36 (v 3)
    | _ => const 0

def atScalars (P : Parameters) (g t H D R : ℂ) : ℕ → ℂ
  | 0 => g
  | 1 => t
  | 2 => H
  | 3 => D
  | 4 => R
  | 5 => P.c12
  | 6 => P.n*P.I₄
  | _ => 0

structure Cols (x : ℕ → ℂ) (i j : ℕ) : Prop where
  q2 : regular x ((chart i j).apply Tables.Q2)
  q3 : regular x ((chart i j).apply Tables.Q3)
  c2 : regular x ((chart i j).apply Tables.C2)
  c3 : regular x ((chart i j).apply Tables.C3)

theorem cols {x y : ℕ → ℂ} {i j : ℕ} (hm : (chart i j).Models x y 36)
    (h : Lead y) : Cols x i j :=
  ⟨hm.zero h.q2,hm.zero h.q3,hm.zero h.c2,hm.zero h.c3⟩

theorem chart_model (e : End) (g t R : ℂ) (i j : ℕ)
    (hi : atScalars e.P g t e.H e.D R i = e.g)
    (hj : atScalars e.P g t e.H e.D R j = e.t)
    (hr : R*(g*t) = e.S)
    (hW : 36*(e.P.n*e.P.I₂) = -17*(g+t)-55+12*e.S+45*e.D+6*R)
    (hp : 18*e.P.pp = -17*g*t+2-6*e.S-9*e.D+36*(e.P.n*e.P.I₂)+6*R*(g+t)) :
    (chart i j).Models (atScalars e.P g t e.H e.D R) (base e.vars) 36 := by
  let x := atScalars e.P g t e.H e.D R
  refine ⟨?_,?_⟩
  · intro _
    change val x (const 36) = 36
    rw [num _ _ rfl]; norm_num
  intro u hu
  simp only [chart,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Gives x (sm 36 (v i)) (36*e.g)
    rw [← hi]
    simpa only [sm,Int.cast_ofNat] using (num x 36).mul (var x i)
  · change Gives x (sm 36 (v j)) (36*e.t)
    rw [← hj]
    simpa only [sm,Int.cast_ofNat] using (num x 36).mul (var x j)
  all_goals
    intro _
    simp (disch := decide +kernel) only [chart,W,pp,prod,sm,val_plus,val_collect,val_times,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      fun k => var (atScalars e.P g t e.H e.D R) k rfl,
      fun k => num (atScalars e.P g t e.H e.D R) k rfl]
    norm_num [atScalars,base,End.vars]
  · exact hr
  · linear_combination -hW + 12*hr
  · linear_combination -2*hp - 2*hW + 12*hr

end
end QS.ClockCurve.Rational.Projection.Nonreal
