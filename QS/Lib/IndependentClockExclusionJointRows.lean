module

public import QS.Lib.IndependentClockExclusionJointFace
public import QS.Lib.IndependentClockExclusionAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! Transfer the combined M,N comparison without assuming that either
row has a nonzero leading term. -/

public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert MomentField

variable {u : Site} {a l r : ℚ} {v : Vertex} {L R : ℤ} {p q : CPoly}
    {A B f : Formula}

theorem sum_formula {σ : ℕ → Formula} (h : checkSum σ p q B f = true) (z : ℕ → Ser) :
    eval (fun i => (σ i).val z) p + B.val z * eval (fun i => (σ i).val z) q = f.val z := by
  simp only [checkSum,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← val_substitute z σ h.1.1.1.1,← val_substitute z σ h.1.1.1.2,
    ← Formula.eval_poly _ h.1.2,← h.2,Formula.eval_poly _ h.1.1.2,Formula.val,Formula.val]

theorem scale_ge (h : u.Growing a) (hx : A.val (environment u a 1) = (a:Ser)) :
    OrdGe u.o ((scaleM A).val (environment u a 1)) (-(2+a)) := by
  simp only [scaleM,prod,k2,Formula.val,hx,val_power,
    show environment u a 1 0 = u.k from rfl,show environment u a 1 5 = u.P from rfl]
  exact (u.ho.ge_mul (u.bounded (intCast_mem _ 4)) (u.ho.ge_mul (u.bounded (u.rational a))
    (u.ho.ge_mul h.speed.speed.bound (u.ho.ge_pow (.of_eq u.ok) 2)))).mono
      (by push_cast; linarith)

theorem Between.joint_row (he : Between v point l r a 1)
    (h : u.Growing a) (ha : a ≤ 1)
    (hx : A.val (environment u a 1) = (a:Ser))
    (hp : good v.w point.w L 7 p = true) (hq : good v.w point.w R 4 q = true)
    (hl : l*L+r*7 = 4+3*a) (hr : l*R+r*4 = 2+2*a)
    (ht : checkSum (model A unit true) (top v.w point.w L 7 p) (top v.w point.w R 4 q)
      (scaleM A) f = true)
    (hn : eval u.jets p = 0) (hm : eval u.jets q = 0) :
    Higher u.o (f.val (environment u a 1)) (-(4+3*a)) := by
  have hy := h.speed.spin
  rw [max_eq_left ha] at hy
  have ht' := proxy_val h.speed h.tilt hy
  have hb : unit.val (environment u a 1) = ((1:ℚ):Ser) := by simp [unit,Formula.val]
  rw [← sum_formula ht,funext (agree (environment u a 1) A unit hx hb true),
    mul_comm ((scaleM A).val _)]
  refine Higher.add ?_ u.ho ?_
  · exact (he.compare ht' hp hn).mono (by push_cast; linarith)
  exact ((he.compare ht' hq hm).mul_ge u.ho (scale_ge h hx)).mono (by push_cast; linarith)

theorem at_point (h : good base.w point.w L R p = true) :
    good point.w point.w R R p = true := by
  simp only [good,List.all_eq_true,decide_eq_true_eq] at h ⊢
  exact fun e hm => ⟨(h e hm).2,(h e hm).2⟩

theorem joint_value (h : u.Growing a) (ha : a ≤ 1) :
    ∃ A : Formula, A.val (environment u a 1) = (a:Ser) ∧
      Higher u.o ((joint A (decide (a = 1))).val (environment u a 1)) (-(4+3*a)) := by
  have hm := tail_zero h ha
  rcases ha.eq_or_lt with rfl|hl
  · have he : Between point point (1/2) (1/2) 1 1 := by constructor <;> norm_num [point]
    have hb : unit.val (environment u 1 1) = ((1:ℚ):Ser) := by simp [unit,Formula.val]
    exact ⟨unit,hb,he.joint_row h le_rfl hb (at_point bound_n) (at_point tail_m)
      (by norm_num) (by norm_num) joint_linear u.data.four_rows.2 hm⟩
  have he : Between base point (1-a) a a 1 :=
    ⟨by linarith,h.speed.positive,by simp [base,point],by simp [base,point],by simp [base,point]⟩
  rw [decide_eq_false hl.ne]
  exact ⟨alpha,rfl,he.joint_row h hl.le (A := alpha) rfl bound_n tail_m (by push_cast; ring)
    (by push_cast; ring) joint_sub u.data.four_rows.2 hm⟩

end QS.ClockExclusion.Edge
