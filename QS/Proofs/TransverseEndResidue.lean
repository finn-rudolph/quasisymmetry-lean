module

public import QS.Data.TransverseEndWeakZero
public import QS.Proofs.TransverseEndGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At K = 0, homogenizing C after Q leaves the linear factor 29X−88Y. The cubic from M does not vanish there. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

private theorem weak_norm (h : Correct z)
    (d : PairTop z s z.X z.p z.T (-2) 2 2 2 2 X Y (X-Y) T)
    (r : 2*T = 1-X^2+2*X*Y) :
    (X-Y)^2+T^2 = 0 := by
  by_contra n
  have ng : -4*(T^2+X^2-2*X*Y+Y^2) ≠ 0 := mul_ne_zero (by norm_num)
    (by intro e; apply n; linear_combination e)
  have q := (mul_eq_zero.mp (edge_WeakZeroQ h.Q d)).resolve_left ng
  have c := (mul_eq_zero.mp (edge_WeakZeroC h.C d)).resolve_left ng
  have m := (mul_eq_zero.mp (edge_WeakZeroM h.M d)).resolve_left ng
  have et : T = -X^2+13*X*Y-32*Y^2 := by linear_combination 2*r - q
  have eu : 1 = -X^2+24*X*Y-64*Y^2 := by linear_combination 3*r - 2*q
  have ny : Y ≠ 0 := by
    intro e
    rw [e] at et eu
    apply n
    rw [e]
    linear_combination (T+1)*et - T*eu
  have e1 : -864*Y^3*(29*X-88*Y) = 0 := by
    linear_combination c - (66*T-39*X^2+1044*X*Y-2496*Y^2-198)*et -
      (88+39*X^2-615*X*Y+60*Y^2)*eu
  have e2 : 96*Y^3*(783*X^3+9012*X^2*Y-73724*X*Y^2+118816*Y^3) = 0 := by
    linear_combination m - (558*T^2-345*T*X^2+9552*T*X*Y-25008*T*Y^2-1539*T+
      345*X^4-14037*X^3*Y+160224*X^2*Y^2+1238*X^2-630768*X*Y^3-26487*X*Y+
      800256*Y^4+62102*Y^2+1418)*et -
      (-412+587*X^2-6608*X*Y+23259*Y^2+1418*(-X^2+13*X*Y-32*Y^2)-
      525*X^4+20127*X^3*Y-218352*X^2*Y^2-1719*X^2*(-X^2+13*X*Y-32*Y^2)+
      985530*X*Y^3+27552*X*Y*(-X^2+13*X*Y-32*Y^2)-1495152*Y^4-
      77898*Y^2*(-X^2+13*X*Y-32*Y^2)-1539*(-X^2+13*X*Y-32*Y^2)^2)*eu
  have p := (mul_eq_zero.mp e1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ny))
  have t := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ny))
  apply pow_ne_zero 3 ny
  linear_combination (-9)*(-841*X^2/10240-27521*X*Y/23040+283963*Y^2/69120)*p -
    841/30720*t

/-- The two possible residues, including the slower leading speed. -/
structure ZeroFace (z : Jet F) (s : Scale o z.K E) (J I : F) (L X Y T : E) : Prop
    extends SignAt z s J I L where
  data : EndJet z s J 2 Y
  K : s.Top z.K (-2) 1
  tilt : s.Top z.X 2 X
  spin : s.Top z.T 2 T
  small : s.Top (z.minus I) 2 0
  speed : Y = X-L*T
  branches : X = L ∨ X = (2*T-1)*L

theorem EndJet.zeroFace (d : EndJet z s J 2 Y) (h : Correct z)
    (hk : s.Top z.K (-2) 1) (x : s.Top z.X 2 X) (j : J^2 = -1) :
    ∃ I L T, ZeroFace z s J I L X Y T := by
  have dx := d.diff d.X x
  have sq := (x.pow 2).change (show ((2:ℕ):ℚ)*2 = 2+2 by norm_num)
  have a := (hk.mul (dx.sub sq)).change (show -(2:ℚ)+(2+2) = 2 by norm_num)
  have r := (hk.recip h.unit).change (by norm_num : -(-(2:ℚ)) = 2)
  let Z := (1-X^2+2*X*Y)/2
  have t : s.Top z.T 2 Z := by
    rw [h.toRates.spin_eq]
    exact ((a.add r).divNum 2).trans (by dsimp [Z];push_cast;ring)
  have e : 2*Z = 1-X^2+2*X*Y := by dsimp [Z];ring
  have p := d.plusZer hk x
  have w := weak_norm h (d.pair hk x p t) e
  obtain ⟨I,L,l,m⟩ := chooseSign j p t w
  have v := (p.sub (l.top.times t)).unique m
  refine ⟨I,L,Z,l,d,hk,x,t,m,by linear_combination -v,?_⟩
  have u : (X-L)*(X-(2*Z-1)*L) = 0 := by
    linear_combination -e + 2*X*v + (2*Z-1)*l.image
  exact (mul_eq_zero.mp u).imp sub_eq_zero.mp sub_eq_zero.mp

end

end QS.RankTransverse.V
