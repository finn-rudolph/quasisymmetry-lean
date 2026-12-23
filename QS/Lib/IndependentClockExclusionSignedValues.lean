module

public import QS.Lib.IndependentClockExclusionBoundedValues
public import QS.Lib.IndependentClockExclusionSignedFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! The steep square and the two intermediate Q expressions. -/

public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert MomentField

variable {u : Site} {a b : ℚ} {hot : Bool} {j : ℂ}

theorem hot_top (h : u.Ordinary a) (hx : u.Lead u.x (value u a true) a) (ha : 1 < a) :
    Higher u.o (-20*(a:Ser)*u.P^2*(u.Y^2+((a:Ser)+1)^2*u.P^2)) (-(4*a)) := by
  have he : Between point steep 1 (a-1) a a :=
    ⟨one_pos,by linarith,by simp [point,steep],by simp [point,steep],by simp [point,steep]⟩
  have hy := h.spin
  rw [max_eq_right ha.le] at hy
  have hq := he.row h hx hy (A := alpha) rfl (B := alpha) rfl steep_hot u.data.four_rows.1.q
  simp only [steepHotQ,prod,p2,y2,plusOne,alpha,power,Formula.val] at hq
  simp only [show environment u a a 4 = (a:Ser) from rfl,show environment u a a 5 = u.P from rfl,
    show environment u a a 12 = u.Y from rfl] at hq
  convert hq using 1 <;> push_cast <;> ring

theorem between_value {p : CPoly} {f : Formula}
    (h : u.Ordinary a) (hx : u.Lead u.x (value u a hot) a)
    (hj : j^2 = -1) (hb : 2-a < b) (ha : b < a) (hy : OrdGe u.o (component u j) (-b))
    (hc : changeOk p = true) (hz' : eval u.jets p = 0)
    (ht : (allThree point down steep 4 2 4 (changeSign p) &&
      check (model alpha beta hot) 44 (faceThree point down steep 4 2 4 (changeSign p)) f) = true) :
    Higher u.o (f.val (signedEnv u a b j)) (-(3*a+b)) := by
  have he : Triangle point down steep 1 ((a-b)/2) ((a+b-2)/2) a b := by
    constructor <;> norm_num [point,down,steep] <;> linarith
  rw [Bool.and_eq_true] at ht
  have hz : eval (signedJets u j) (changeSign p) = 0 := change_zero hc hj hz'
  have hv := (he.face (signed_lead h hx hy) ht.1).small.neg u.ho
  rw [hz,zero_sub,neg_neg] at hv
  rw [← formula ht.2]
  rw [funext (agree (signedEnv u a b j) alpha beta rfl rfl hot)]
  exact hv.mono (by push_cast; linarith)

theorem intermediate (h : u.Ordinary a) (hx : u.Lead u.x (value u a hot) a)
    (hj : j^2 = -1) (hb : 2-a < b) (ha : b < a) (hy : OrdGe u.o (component u j) (-b)) :
    Higher u.o (((if hot then 4*(a+1)*(3*a+2*b)*(b-a-2)
       else 8*(a+b)*(2*a+b-2):ℚ):Ser) * (u.P^3*component u j)) (-(3*a+b)) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have ha' : signedEnv u a b j 4 = (a:Ser) := rfl
  have hb' : signedEnv u a b j 6 = (b:Ser) := rfl
  have hp : signedEnv u a b j 5 = u.P := rfl
  have hy' : signedEnv u a b j 12 = component u j := rfl
  cases hot
  · have ht := between_value h hx hj hb ha hy Q_ok u.data.four_rows.1.q between_cold
    simp only [middleCold,prod,sum,power,alpha,beta,Formula.val,ha',hb',hp,hy'] at ht
    simp only [Bool.false_eq_true,ite_false]
    convert ht using 1
    push_cast
    ring
  have ht := between_value h hx hj hb ha hy Q_ok u.data.four_rows.1.q between_hot
  simp only [middleHot,prod,sum,power,alpha,beta,plusOne,Formula.val,ha',hb',hp,hy'] at ht
  simp only [ite_true]
  convert ht using 1
  push_cast
  ring

end QS.ClockExclusion.Edge
