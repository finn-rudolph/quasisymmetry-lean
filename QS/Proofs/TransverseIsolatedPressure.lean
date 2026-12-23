module

public import QS.Proofs.TransverseIsolatedRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Inspect the corrected M row directly. Only the six quadratic terms, the one linear spin term,
and the two terms which cancel via Q survive the joint grading. The quadratic in the pressure
constraint agrees with that found independently in `ParticularAlgebraicity`. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Projective.Isolated.Setup

open QS.Spin

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F}
  {h : Setup z} {i : ℕ}

def principal (z : Jet F) :=
  16*angular z*z.T^3-Spin.quad z.X z.p (radial z)*z.T^2 +
    124*radialError z*z.T^2-372*z.r*z.T^3

variable (q : Weight h.path.chart i)
include q

set_option maxRecDepth 8192 in
-- Collect the entire M polynomial on the three polar jets and prove both degree tests.
set_option maxHeartbeats 24000000 in
theorem pressure_tail : h.Grade 6 (i+1) (2*z.M-z.G*(z.r*principal z)) := by
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
  have hi := q.hi
  have lo := q.lo
  simp only [Jet.M]
  rw [hp₃,ht₃,hp₂,ht₂,hp,ht]
  simp only [Jet.G,radial₂,angular₂,radial₃,angular₃,principal,Spin.quad,radialError,principalA]
  ring_nf
  repeat' first | apply Grade.add | apply Grade.sub
  all_goals apply Grade.raise q
  all_goals
    repeat' first
    | exact Grade.x | exact Grade.p | exact Grade.t | exact Grade.a | exact Grade.b q
    | exact Grade.s q | exact Grade.K | exact Grade.r | exact da q
    | exact dda q | exact ddb q
    | apply Grade.mul | apply Grade.pow | apply Grade.frac | apply Grade.minus
    | apply Grade.num | apply Grade.real | decide | omega

omit q in
private theorem normalize_pressure (h : Setup z) :
    h.path.c^4*principal z =
      (16*h.path.chart.b - Spin.quad h.path.chart.x h.path.chart.u h.path.chart.a) +
      124*(h.path.c^2*radialError z-3*h.path.chart.z) := by
  change h.path.c^4*principal z =
    (16*(h.path.c*angular z) - Spin.quad (h.path.c*z.X) (h.path.c*z.p) (h.path.c*radial z)) +
    124*(h.path.c^2*radialError z-3*(h.path.c*z.r))
  rw [principal]
  have e : Spin.quad (h.path.c*z.X) (h.path.c*z.p) (h.path.c*radial z) =
      h.path.c^2*Spin.quad z.X z.p (radial z) := by unfold Spin.quad; ring
  rw [e]
  linear_combination ((16*angular z-372*z.r)*h.path.c*((h.path.c*z.T)^2+h.path.c*z.T+1) +
    (124*radialError z-Spin.quad z.X z.p (radial z))*h.path.c^2*(h.path.c*z.T+1))*h.ct

theorem pressure_row : h.path.Pressure i := by
  obtain ⟨a,ha,e⟩ := radial_term q
  have ht := divideG (n := 4) (by rw [h.M,mul_zero] : 2*z.M = 0) (pressure_tail q)
  have he := h.k.mul ht
  rw [mul_left_comm,← mul_assoc z.K,h.unit,one_mul,zero_add,normalize_pressure h,e,add_sub_cancel_left] at he
  have lo := q.lo
  unfold Orbit.Pressure
  simpa only [add_sub_cancel_right] using he.sub (((Form.num 124).mul (q.z.mul ha)).mono (by omega))

omit q in
theorem filtered (h : Setup z) : Rows h.path.chart := by
  refine Orbit.rows (h.path.n.pow 2).neg ?_ (fun _ => radial_row) (fun _ => angular_row)
    (fun _ => pressure_row)
  change z.D z.X = z.X^2+2*z.r*z.T+ -(z.r^2)
  rw [h.dX,sub_eq_add_neg]

end
end QS.RankTransverse.V.Fast.Projective.Isolated.Setup
