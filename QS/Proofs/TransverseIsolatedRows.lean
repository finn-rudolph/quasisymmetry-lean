module

public import QS.Proofs.TransverseIsolatedGrade
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The three local rows on the corrected transverse jet. Q contributes
3r/T to the radial error. In C this changes the coefficient of r/T
from −22 to −10. In M it cancels the −372 term exactly. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Projective.Isolated.Setup

open QS.MomentField QS.Spin

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F}
  {h : Setup z} {n i k : ℕ} {f u : F}

theorem divideG (g : u = 0) (m : h.Grade (n+2) k (u-z.G*f)) : h.Grade n k f := by
  rw [g,zero_sub,Grade,mul_neg] at m
  have he := (Form.guard (w := h.path.chart)).mul m.neg
  rw [neg_neg,pow_add,mul_assoc,mul_left_comm _ (h.path.c^n)] at he
  have eg := h.inv
  rw [mul_comm] at eg
  rw [← mul_assoc _ _ (z.G*f),← eg,inv_mul_cancel_left₀ h.spin,zero_add] at he
  exact he

private theorem next (h : Setup z) : h.Grade 2 0 (radialSecond z) := by
  apply h.regular
  have hI := Term.real (z := z) z.c.I
  have hj := Term.real (z := z) z.c.j
  have hd : Term z 0 (Tilt.d z) := (Term.num 2).sub (.real _)
  have ht : Term z 2 (z.D z.p) := by
    rw [(component_rates h.toFlow h.spin).1]
    exact (Term.p.mul .a).sub (Term.t.mul .b)
  have ha := (Term.x.mul .p).mul hI.sq
  have hb := ha.add ((hj.mul .x).mul .t)
  have c := ((hd.mul Term.x.sq).sub (((Term.num 6).mul .x).mul .p)).add ((Term.num 2).mul ht)
  have e := (hb.add ((Term.k.frac 4).mul c)).sub ((hj.mul .p).mul .r).up
  have g := e.add (((hI.sq.mul .r).sub hd).mul .t).up
  have l := (g.add ((hd.mul .r).frac 4).up.up).add hI.up.up
  exact (l.sub ((Term.real _).frac 2).up.up).sub Term.t.up

variable (q : Weight h.path.chart i)
include q

theorem radial_term :
    ∃ a, Form h.path.chart i a ∧
      h.path.c^2 * radialError z = 3*h.path.chart.z + h.path.chart.z*a := by
  let t := -2*z.r^2+2*algebraMap ℝ F z.c.I*z.r-(1+h.path.chart.u^2)⁻¹*(h.path.c^2*radialSecond z)
  have hr : Form h.path.chart 0 z.r := h.path.n
  have ht : Form h.path.chart 0 t :=
    ((((Form.num 2).neg.mul (hr.pow 2)).add (((Form.num 2).mul (Form.real _)).mul hr))).sub
      (Form.guard.mul (next h))
  refine ⟨h.path.chart.b+h.path.c*t*z.r⁻¹,
    q.b.add (((h.path.cis q.z).mul ht).mul h.path.invN),?_⟩
  rw [radialIdentity h.toCorrect,h.inv,radialFirst]
  change _ = 3*(h.path.c*z.r)+h.path.c*z.r*(h.path.c*angular z+h.path.c*t*z.r⁻¹)
  have hr₀ : z.r ≠ 0 := h.path.hN
  rw [mul_add (h.path.c*z.r),mul_assoc h.path.c z.r (_*z.r⁻¹),
    mul_comm _ z.r⁻¹,mul_inv_cancel_left₀ hr₀]
  unfold t
  linear_combination 3*h.path.c*z.r*h.ct

theorem radial_row : h.path.Radial i := by
  obtain ⟨a,ha,e⟩ := radial_term q
  refine ⟨a,ha,?_⟩
  change 2*(h.path.c^2*(z.D (radial z)+2*radial z^2)) =
    h.path.c*z.X*(h.path.c*z.p)+h.path.c*z.X*(h.path.c*radial z)+
      4*(h.path.c*z.p)*(h.path.c*radial z) + _
      + _
  rw [radialError,principalA] at e
  linear_combination e

/-- Only the constant part of the quadratic correction and the
linear part of the radial multiplier matter here. Compare the full
ordinary calculation in TransversePolarC. -/
def correction (z : Jet F) :=
  angularError z - radialError z*(4*z.T-2*angular z) + 22*z.r*z.T^2

set_option maxRecDepth 8192 in
-- Normalize the corrected C row in the two degrees, including both third jets.
set_option maxHeartbeats 8000000 in
theorem angular_tail : h.Grade 4 i (-2*z.C-z.G*correction z) := by
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
  have hi := q.hi
  simp only [Jet.C]
  rw [hp₃,ht₃,hp₂,ht₂,hp,ht]
  simp only [Jet.G,radial₂,angular₂,radial₃,angular₃,correction,radialError,
    angularError,principalA,rate]
  ring_nf
  repeat' first | apply Grade.add | apply Grade.sub
  all_goals apply Grade.raise q
  all_goals
    repeat' first
    | exact Grade.x | exact Grade.p | exact Grade.t | exact Grade.a | exact Grade.b q
    | exact Grade.s q | exact Grade.K | exact Grade.r | exact Grade.one | exact da q
    | apply Grade.mul | apply Grade.pow | apply Grade.frac | apply Grade.minus
    | apply Grade.num | apply Grade.real | decide | omega

omit q in
private theorem normalized (h : Setup z) :
    2*h.path.H - Spin.angular h.path.chart.x h.path.chart.u h.path.chart.a h.path.chart.b
      h.path.chart.s = h.path.c^3*angularError z := by
  change 2*(h.path.c^3*(z.D (second z)+4*radial z*second z)) -
    Spin.angular (h.path.c*z.X) (h.path.c*z.p) (h.path.c*radial z) (h.path.c*angular z)
      (h.path.c^2*second z) = _
  rw [Spin.angular,angularError,rate]
  linear_combination (-5*(h.path.c*z.X)^2-13*(h.path.c*z.X)*(h.path.c*radial z)+
    4*(h.path.c*angular z)^2)*h.ct

theorem angular_row : h.path.Angular i := by
  obtain ⟨a,ha,e⟩ := radial_term q
  have t := divideG (n := 2) (by rw [h.C,mul_zero] : -2*z.C = 0) (angular_tail q)
  have hg := ((((Form.num 4).mul ha).sub ((Form.num 6).mul q.b))).sub
    ((((Form.num 2).mul ha).mul q.b).mono (by omega))
  rw [zero_add] at hg
  refine ⟨_,(Form.mul t h.path.invN).add hg,?_⟩
  have es : h.path.chart.z*(h.path.c^2*correction z*h.path.N⁻¹) =
      h.path.c*(h.path.c^2*correction z) := by
    change h.path.c*h.path.N*_ = _
    rw [mul_assoc,mul_comm _ h.path.N⁻¹,mul_inv_cancel_left₀ h.path.hN]
  rw [mul_add h.path.chart.z,es]
  have eg : h.path.c^3*angularError z = h.path.c*(h.path.c^2*correction z) +
      (h.path.c^2*radialError z)*(4-2*h.path.chart.b)-22*h.path.chart.z := by
    rw [correction,show h.path.chart.b = h.path.c*angular z from rfl,
      show h.path.chart.z = h.path.c*z.r from rfl]
    linear_combination (4*h.path.c^2*radialError z - 22*h.path.c*z.r*(h.path.c*z.T+1))*h.ct
  linear_combination normalized h + eg + (4-2*h.path.chart.b)*e

end
end QS.RankTransverse.V.Fast.Projective.Isolated.Setup
