module

public import QS.Proofs.CoreZeroGainPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Periodic transport for both real traces. The estimate at the next
degree uses a real algebraic relation in place of the derivative of the
second trace. There is no lower bound on its coefficient. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set
noncomputable section

variable {f g h u : Wave}

theorem total_bound (c : ContinuousOn f time) : |total f| ≤ period * length f := by
  have p := period_pos
  have l := pos f
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  apply (total_sq c).trans
  exact mul_le_mul_of_nonneg_right (by nlinarith [per]) (sq_nonneg _)

theorem split (cf : ContinuousOn f time) (cg : ContinuousOn g time) :
    length f ≤ 2 * (length g + length (fun t => f t-g t)) := by
  simpa only [add_sub_cancel] using
    add_bound cg (show ContinuousOn (fun t => f t-g t) time from cf.sub cg)

theorem neg (f : Wave) : length (fun t => -f t) = length f := by
  simp only [length,energy,neg_sq]

def transportCost := (2 * period + 3) * (6 * period + 3)

theorem cost_pos : 0 < transportCost := by
  have := period_pos
  unfold transportCost
  positivity

private theorem cost_aux {A B C F G : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hF : F ≤ A + 4 * period * (G+B))
    (hG : G ≤ period * B + 2 * period * C) :
    F+G ≤ transportCost * (A+B+C) := by
  have p := period_pos
  unfold transportCost
  nlinarith only [hA,hB,hC,hF,hG,mul_le_mul_of_nonneg_left hG p.le,
    mul_nonneg p.le hA,mul_nonneg p.le hB,mul_nonneg p.le hC,
    mul_nonneg (sq_nonneg period) hA,mul_nonneg (sq_nonneg period) hB,
    mul_nonneg (sq_nonneg period) hC]

/-- The mean of the second trace is supplied by the first transport,
so only the first trace requires a mean estimate. -/
theorem pair (p : Loop f u) (q : Loop g h) :
    length f + length g ≤ transportCost *
      (|total f| + length (fun t => u t - g t) + length h) := by
  apply cost_aux (abs_nonneg _) (pos _) (pos _)
  · have a := split p.cont q.base
    linarith only [p.poincare,mul_le_mul_of_nonneg_left a period_pos.le]
  · have a := total_bound (show ContinuousOn (fun t => u t - g t) time from p.cont.sub q.base)
    rw [total_sub p.cont q.base,p.zero,zero_sub,abs_neg] at a
    exact q.poincare.trans (add_le_add a le_rfl)

private theorem cost_weighted {A B C F G D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hF : F ≤ A + 2 * period * D)
    (hG : G ≤ 2 * (D+B)) (hD : D ≤ 2*(B+C)) :
    F+G ≤ transportCost * (A+B+C) := by
  have p := period_pos
  unfold transportCost
  nlinarith only [hA,hB,hC,hF,hG,hD,mul_le_mul_of_nonneg_left hD p.le,
    mul_nonneg p.le hA,mul_nonneg p.le hB,mul_nonneg p.le hC,
    mul_nonneg (sq_nonneg period) hA,mul_nonneg (sq_nonneg period) hB,
    mul_nonneg (sq_nonneg period) hC]

/-- No normalization by p or by r. The two terms in the last norm
are the real row from the second pressure equation. -/
theorem weighted (a r : ℝ) (p : Loop f u) (cg : ContinuousOn g time) :
    |a| * (length f + length g) ≤ transportCost *
      (|a| * |total f| + |a| * length (fun t => u t - g t) +
        length (fun t => a*g t + r*f t)) := by
  rw [mul_add]
  apply cost_weighted (D := |a| * length u)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (abs_nonneg _) (pos _)) (pos _)
  · linarith only [mul_le_mul_of_nonneg_left p.poincare (abs_nonneg a)]
  · have b := split cg p.cont
    have e : length (fun t => g t - u t) = length (fun t => u t - g t) := by
      rw [← neg (fun t => u t - g t)]
      simp only [neg_sub]
    rw [e] at b
    linarith only [mul_le_mul_of_nonneg_left b (abs_nonneg a)]
  · have c₁ : ContinuousOn (fun t => a*(u t - g t)) time :=
      continuousOn_const.mul (p.cont.sub cg)
    have c₂ : ContinuousOn (fun t => a*g t + r*f t) time :=
      (continuousOn_const.mul cg).add (continuousOn_const.mul p.base)
    have b := add_bound c₁ c₂
    have e : (fun t => a*(u t - g t)+(a*g t+r*f t)) =
        (fun t => a*u t+r*f t) := by funext t; ring
    rw [e,scale] at b
    exact (p.skew a r).trans b

end
end QS.CoreZero.Orbit
