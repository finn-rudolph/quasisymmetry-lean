module

public import QS.Proofs.TransverseEndSub
public import QS.Proofs.TransverseEndSetup
public import QS.Proofs.TransverseInvEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At linear tilt there are only three possibilities, one of them with a nonzero leading spin. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

def PureRoot (z : Jet F) (s : Scale o z.K E) (Y : E) (y : ℝ) : Prop :=
  Y^2 = s.real y ∧ z.c.e = -6-80*y ∧
  ((y = -1/9 ∧ z.c.higher 2 2 = 3*(79/162)) ∨
   (y = 5/583 ∧ z.c.higher 2 2 = 3*(2414751/679778)))

def MixedRoot (z : Jet F) (Y T : E) : Prop :=
  Y^2 = -3711/57904 ∧ T^2 = 119795/57904 ∧
    z.c.e = -169/4 ∧ z.c.higher 2 2 = 5218041/14476

theorem Growing.linearPair (w : Growing z s J 1 Y) (t : s.Top z.T 1 T) :
    PairTop z s z.X z.p z.T 2 1 1 1 1 Y Y (2*Y) T := by
  simpa only [Rat.cast_one,mul_one,one_add_one_eq_two,mul_comm Y (2:E)] using w.pair t

set_option maxHeartbeats 1500000 in -- the leading system is quadratic in the two squares
theorem Growing.roots (w : Growing z s J 1 Y) (h : Correct z) (t : s.Top z.T 1 T) :
    (T = 0 ∧ ∃ y, PureRoot z s Y y) ∨ MixedRoot z Y T := by
  have d := w.linearPair t
  have q := (mul_eq_zero.mp (edge_LinTiltQ h.Q d)).resolve_left
    (neg_ne_zero.mpr (pow_ne_zero _ w.nz))
  have m := (mul_eq_zero.mp (edge_LinTiltM (w.crossProfile h le_rfl) h.M d)).resolve_left
    (neg_ne_zero.mpr (pow_ne_zero _ w.nz))
  have n := (mul_eq_zero.mp (edge_LinTiltN h.N d)).resolve_left (pow_ne_zero _ w.nz)
  have r : 24*(101*T^4-4843*T^2*Y^2-554*T^2-20988*Y^4-2152*Y^2+20) = 0 := by
    linear_combination n-2*m-(-96*s.real z.c.e-16*T^2+3565*Y^2+168)*q
  rw [show T^4=(T^2)^2 by ring,show Y^4=(Y^2)^2 by ring] at m
  by_cases e : T = 0
  · left
    refine ⟨e,?_⟩
    rw [e] at r q m
    have f : (9*Y^2+1)*(583*Y^2-5) = 0 := by linear_combination -r/96
    rcases mul_eq_zero.mp f with l|l
    · have y : Y^2 = -1/9 := by linear_combination l/9
      rw [y] at m q
      have i : s.real z.c.e = 26/9 := by linear_combination q
      rw [i] at m
      refine ⟨-1/9,by rw [map_div₀,map_neg,map_one,map_ofNat,y],?_,Or.inl ⟨rfl,?_⟩⟩
      · apply s.real.injective
        rw [map_sub,map_neg,map_mul,map_div₀,map_neg,map_one,map_ofNat,map_ofNat,map_ofNat,i]
        ring
      apply s.real.injective
      rw [map_mul,map_div₀,map_ofNat,map_ofNat,map_ofNat]
      linear_combination m/36
    · have y : Y^2 = 5/583 := by linear_combination l/583
      rw [y] at m q
      have i : s.real z.c.e = -3898/583 := by linear_combination q
      rw [i] at m
      refine ⟨5/583,by rw [map_div₀,map_ofNat,map_ofNat,y],?_,Or.inr ⟨rfl,?_⟩⟩
      · apply s.real.injective
        rw [map_sub,map_neg,map_mul,map_div₀,map_ofNat,map_ofNat,map_ofNat,map_ofNat,i]
        ring
      apply s.real.injective
      rw [map_mul,map_div₀,map_ofNat,map_ofNat,map_ofNat]
      linear_combination m/36
  right
  have c := (mul_eq_zero.mp (edge_LinTiltC h.C d)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) e) (pow_ne_zero _ w.nz))
  have u : 16*T^2+64*Y^2-29 = 0 := by linear_combination c-3*q
  have y : Y^2 = -3711/57904 := by
    linear_combination ((38784*T^2-2014848*Y^2-142440)*u-256*r)/(1080*57904)
  have t' : T^2 = 119795/57904 := by linear_combination (u-64*y)/16
  rw [y,t'] at m q
  have i : s.real z.c.e = -169/4 := by linear_combination q
  rw [i] at m
  refine ⟨y,t',?_,?_⟩
  · apply s.real.injective
    rw [map_div₀,map_neg,map_ofNat,map_ofNat,i]
  apply s.real.injective
  rw [map_div₀,map_ofNat,map_ofNat]
  linear_combination m/36

variable [CharZero LField] {v : Jet LField} {o' : LField → ℚ} {s' : Scale o' v.K E}

theorem PureRoot.linearEnd {y : ℝ} (u : PureRoot v s' Y y)
    {j : LField} (w : Growing v s' j 1 Y) (h : Correct v) : LinearEnd v o' y := by
  have x : s'.Top v.X 1 Y := by simpa using w.tilt
  exact ⟨u.2.1,u.2.2,Scale.Top.lin s' w.K x h.unit y u.1⟩

end

end QS.RankTransverse.V
