module

public import QS.Lib.IndependentClockExclusionGrowingFace
public import QS.Lib.IndependentClockExclusionLine
public import QS.Lib.IndependentClockExclusionCorner
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Transfer for linear and sublinear speed with divergent tilt. -/

public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert MomentField

variable {u : Site} {a b : ℚ}

theorem d_val :
    profileD.val (environment u a b) = c u.d₀ := by
  have hm : environment u a b 25 = c (u.d.profiles.b 2 0) := ActiveClock.taylor_const _ _
  have hn : environment u a b 27 = c (u.d.profiles.b 0 2) := ActiveClock.taylor_const _ _
  have hp : environment u a b 37 = c u.d.profiles.pp := ActiveClock.taylor_const _ _
  simp only [profileD,sum,Formula.val,hm,hn,hp]
  unfold Site.d₀
  simp only [map_sub,map_add,map_mul,map_ofNat]
  push_cast
  ring

theorem sublinear (h : u.Growing a) (ha : a < 1) :
    Higher u.o ((a:Ser)*u.P^2*((a:Ser)*u.k^2*(c u.d₀-4) - 4*u.k^2 -
      4*((a:Ser)+4)*u.Y^2)) (-(2+2*a)) ∧
    Higher u.o (6*u.Y*u.P^2*(u.k^2*(3*(c u.d₀-2)*(a:Ser)^2+2*(a:Ser)+9)
      + u.Y^2*(-18*(a:Ser)^2-58*(a:Ser)))) (-(3+2*a)) := by
  have he : Between base point (1-a) a a 1 :=
    ⟨by linarith,h.speed.positive,by simp [base,point],by simp [base,point],by simp [base,point]⟩
  have hy := h.speed.spin
  rw [max_eq_left ha.le] at hy
  have hr := u.data.four_rows.1
  have hb : unit.val (environment u a 1) = ((1:ℚ):Ser) := by simp [unit,Formula.val]
  have hq := he.row h.speed h.tilt hy (A := alpha) rfl hb sub_q hr.q
  have hc := he.row h.speed h.tilt hy (A := alpha) rfl hb sub_c hr.c
  simp only [subQ,subC,prod,sum,k2,y2,p2,alpha,power,Formula.val,d_val] at hq hc
  simp only [show environment u a 1 0 = u.k from rfl,show environment u a 1 4 = (a:Ser) from rfl,
    show environment u a 1 5 = u.P from rfl,show environment u a 1 12 = u.Y from rfl] at hq hc
  constructor
  · convert hq using 1 <;> push_cast <;> ring
  convert hc using 1 <;> push_cast <;> ring

theorem linear (h : u.Growing 1) :
    Higher u.o (u.P^2*(u.k^2*(c u.d₀-8)-20*(4*u.P^2+u.Y^2))) (-4) ∧
    Higher u.o (6*u.Y*u.P^2*(u.k^2*(3*c u.d₀+5)-76*(4*u.P^2+u.Y^2))) (-5) := by
  have he : Between point point (1/2) (1/2) 1 1 := by constructor <;> norm_num [point]
  have hy := h.speed.spin
  rw [max_self] at hy
  have hr := u.data.four_rows.1
  have hb : unit.val (environment u 1 1) = ((1:ℚ):Ser) := by simp [unit,Formula.val]
  have hq := he.row h.speed h.tilt hy hb hb unit_q hr.q
  have hc := he.row h.speed h.tilt hy hb hb unit_c hr.c
  simp only [unitQ,unitC,prod,k2,y2,p2,norm,power,Formula.val,d_val] at hq hc
  simp only [show environment u 1 1 0 = u.k from rfl,show environment u 1 1 5 = u.P from rfl,
    show environment u 1 1 12 = u.Y from rfl] at hq hc
  constructor
  · convert hq using 1 <;> push_cast <;> ring
  convert hc using 1 <;> push_cast <;> ring

theorem hot_between (h : u.Growing 1)
    (hb : 0 < b) (hb' : b < 1) (hy : u.o u.Y = -b) :
    Higher u.o (6*u.Y*u.P^2*(u.k^2*(3*c u.d₀+4+2*(b:Ser)-(b:Ser)^2)
      - 4*u.P^2*(2*(b:Ser)^3+21*(b:Ser)^2+42*(b:Ser)+11))) (-(4+b)) := by
  have he : Between floor point (1-b) b 1 b :=
    ⟨by linarith,hb,by simp [floor,point],by simp [floor,point],by simp [floor,point]⟩
  have ha : unit.val (environment u 1 b) = ((1:ℚ):Ser) := by simp [unit,Formula.val]
  have hc := he.row h.speed h.tilt (.of_eq hy) ha (B := beta) rfl hot_middle u.data.four_rows.1.c
  simp only [hotMiddle,prod,sum,p2,k2,power,beta,Formula.val,d_val] at hc
  simp only [show environment u 1 b 0 = u.k from rfl,show environment u 1 b 5 = u.P from rfl,
    show environment u 1 b 6 = (b:Ser) from rfl,show environment u 1 b 12 = u.Y from rfl] at hc
  convert hc using 1 <;> push_cast <;> ring

end QS.ClockExclusion.Edge
