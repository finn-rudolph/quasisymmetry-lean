module

public import QS.Lib.IndependentClockExclusionBoundedFace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Transfer of the bounded-tilt comparisons. -/

public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert MomentField

variable {u : Site} {a b l r : ℚ} {v w : Vertex} {L R : ℤ} {hot : Bool}
    {p : CPoly} {A B f : Formula}

theorem Between.row (h : Between v w l r a b)
    (ho : u.Ordinary a) (hx : u.Lead u.x (value u a hot) a) (hy : OrdGe u.o u.Y (-b))
    (ha : A.val (environment u a b) = (a:Ser)) (hb : B.val (environment u a b) = (b:Ser))
    (ht : test v w L R A B hot p f = true) (hz : eval u.jets p = 0) :
    Higher u.o (f.val (environment u a b)) (-(l*L+r*R)) := by
  rw [test,Bool.and_eq_true] at ht
  rw [← formula ht.2]
  have he : (fun i => (model A B hot i).val (environment u a b)) =
      (fun i => (proxy hot i).val (environment u a b)) := funext (agree _ _ _ ha hb hot)
  rw [he]
  exact h.compare (proxy_val ho hx hy) ht.1 hz

theorem cold (h : u.Ordinary a) (hx : OrdGe u.o u.x 0) :
    u.Lead u.x (value u a false) a :=
  Site.Lead.zero (Higher.of_ge hx (neg_lt_zero.mpr h.positive))

theorem shallow (h : u.Ordinary a) (hx : OrdGe u.o u.x 0) (ha : a < 1) :
    Higher u.o (2*(a:Ser)*u.P^2*(4*u.Y^2+u.k^2)) (-(2+2*a)) ∧
    Higher u.o (6*u.Y*u.P^2*(16*(a:Ser)*u.Y^2+(7*(a:Ser)+9)*u.k^2)) (-(3+2*a)) := by
  have he : Between base point (1-a) a a 1 :=
    ⟨by linarith,h.positive,by simp [base,point],by simp [base,point],by simp [base,point]⟩
  have hy := h.spin
  rw [max_eq_left ha.le] at hy
  have hr := u.data.four_rows.1
  have hb : unit.val (environment u a 1) = ((1:ℚ):Ser) := by simp [unit,Formula.val]
  have hq := he.row h (cold h hx) hy (A := alpha) rfl hb shallow_q hr.q
  have hc := he.row h (cold h hx) hy (A := alpha) rfl hb shallow_c hr.c
  simp only [shallowQ,shallowC,prod,k2,y2,p2,alpha,power,Formula.val] at hq hc
  simp only [show environment u a 1 0 = u.k from rfl,show environment u a 1 4 = (a:Ser) from rfl,
    show environment u a 1 5 = u.P from rfl,show environment u a 1 12 = u.Y from rfl] at hq hc
  constructor
  · convert hq using 1 <;> push_cast <;> ring
  convert hc using 1 <;> push_cast <;> ring

theorem fast (h : u.Ordinary 1) (hx : OrdGe u.o u.x 0) :
    Higher u.o (2*u.P^2*(4*u.Y^2+4*u.P^2+u.k^2)) (-4) ∧
    Higher u.o (96*u.Y*u.P^2*(u.Y^2+u.P^2+u.k^2)) (-5) := by
  have he : Between point point (1/2) (1/2) 1 1 := by constructor <;> norm_num [point]
  have hy := h.spin
  rw [max_self] at hy
  have hr := u.data.four_rows.1
  have hb : unit.val (environment u 1 1) = ((1:ℚ):Ser) := by simp [unit,Formula.val]
  have hq := he.row h (cold h hx) hy hb hb fast_q hr.q
  have hc := he.row h (cold h hx) hy hb hb fast_c hr.c
  simp only [fastQ,fastC,sum,prod,k2,y2,p2,power,Formula.val] at hq hc
  simp only [show environment u 1 1 0 = u.k from rfl,show environment u 1 1 5 = u.P from rfl,
    show environment u 1 1 12 = u.Y from rfl] at hq hc
  constructor
  · convert hq using 1 <;> push_cast <;> ring
  convert hc using 1 <;> push_cast <;> ring

theorem steep_top (h : u.Ordinary a) (hx : OrdGe u.o u.x 0) (ha : 1 < a) :
    Higher u.o (8*(a:Ser)*(3*(a:Ser)-2)*u.P^2*(u.Y^2+u.P^2)) (-(4*a)) := by
  have he : Between point steep 1 (a-1) a a :=
    ⟨one_pos,by linarith,by simp [point,steep],by simp [point,steep],by simp [point,steep]⟩
  have hy := h.spin
  rw [max_eq_right ha.le] at hy
  have hq := he.row h (cold h hx) hy (A := alpha) rfl (B := alpha) rfl steep_q u.data.four_rows.1.q
  simp only [steepQ,prod,p2,y2,alpha,power,Formula.val] at hq
  simp only [show environment u a a 4 = (a:Ser) from rfl,show environment u a a 5 = u.P from rfl,
    show environment u a a 12 = u.Y from rfl] at hq
  convert hq using 1 <;> push_cast <;> ring

end QS.ClockExclusion.Edge
