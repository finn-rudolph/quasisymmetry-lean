module

public import QS.Proofs.CoreZeroGainRealCoefficients
public import QS.Proofs.CoreZeroGainPairSize
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The two real pressure rows. Convert their signed coefficients to
the fixed nonnegative scale used for integration. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {j : ℕ}

def realCost (j) := r.I j+r.K*r.S*r.J j

structure RealRows (j : ℕ) : Prop where
  square : (r.κ^2*r.Z j) =O[sweep] r.I j
  linear : (r.here r.c*r.κ*r.raw j+half*r.here r.frame.line₂*r.Z j)
    =O[sweep] r.realCost j

theorem I_real (j) : r.I j =O[sweep] r.realCost j :=
  left (r.pI j) (mul_nonneg (mul_nonneg r.pK r.pS) (r.pJ _))

theorem M_real (j) : r.M₄ =O[sweep] r.realCost j := (r.M_I _).trans (r.I_real _)

theorem κ_real (j) : (r.κ*r.S*r.J j) =O[sweep] r.realCost j := by
  have h := prod (prod r.coupling_cost (isBigO_refl r.S sweep)) (isBigO_refl (r.J j) sweep)
  rw [add_mul,add_mul] at h
  exact extend_sum (right (r.pI _) (mul_nonneg (mul_nonneg r.pK r.pS) (r.pJ _)))
    (times' (times' (r.M_real _) r.bS) (r.bJ _)) h

theorem sign : ∃ v : Seq, seq v =O[sweep] (1:Sig) ∧ seq v*r.θ = r.K := by
  let v := fun i => if 0 ≤ -r.twist (r.z i) then (1:ℝ) else -1
  refine ⟨v,smaller ?_,?_⟩
  · intro x
    change |v x.1| ≤ 1
    unfold v
    split <;> norm_num
  rw [r.angle_eq]
  funext x
  change v x.1*(-r.twist (r.z x.1)) = |-r.twist (r.z x.1)|
  unfold v
  split
  · next h => rw [one_mul,abs_of_nonneg h]
  · next h => rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

theorem replace_square : Modulo r.M₄ (r.K^2) ((r.start r.frame.height*r.κ)^2) := by
  have q : r.K^2 = r.θ^2 := by
    rw [r.angle_eq]
    funext v
    exact sq_abs _
  rw [q]
  unfold Modulo
  rw [sq_sub_sq]
  exact times r.coupling_mod.symm (r.bθ.add (times r.bκ r.bHeight.1))

theorem normalize : r.start r.c * r.start r.c⁻¹ =ᶠ[sweep] 1 := by
  filter_upwards [r.location] with v hv
  exact mul_inv_cancel₀ (r.frame.force_ne hv.1)

namespace RealRows

variable {r}

theorem trace (h : r.RealRows j) (e : 2 ≤ j) : (r.K^2*r.Z j) =O[sweep] r.I j := by
  apply ((r.replace_square.scale (r.M_I j)).right ((r.bZ e).trans (r.bJ _))).merge
  rw [mul_pow,mul_assoc,sq (r.start _)]
  exact times h.square (times r.bHeight.1 r.bHeight.1)

theorem frozen (h : r.RealRows j) (e : 2 ≤ j) :
    (r.start r.c*r.θ*r.raw j+
      half*r.start r.frame.line₂*r.start r.frame.height*r.Z j) =O[sweep] r.realCost j := by
  have c : Modulo r.M₄ (r.here r.c) (r.start r.c) := r.steady_mod r.steady_force
  have d := r.steady_mod r.steady_line₂
  have k := c.right r.bκ
  have f := (k.right ((r.bRaw e).trans (r.bJ _))).add
    ((d.mul half_bound).right ((r.bZ e).trans (r.bJ _)))
  have a := times ((f.symm.scale (r.M_real _)).merge h.linear) r.bHeight.1
  have p := ((r.coupling_mod.mul r.bForce.1).right ((r.bRaw e).trans (r.bJ _))).scale
    (r.M_real j)
  apply (p.symm.add (Modulo.refl _)).merge
  exact (Modulo.of_eq (by ring)).merge a

theorem sequence (h : r.RealRows j) (e : 2 ≤ j) :
    ∃ u : Seq, (r.K*r.Wt j+seq u*r.Z j) =O[sweep] r.realCost j := by
  obtain ⟨v,b,k⟩ := r.sign
  let u : Seq := fun i => v i*r.q (r.z i)*(r.c (r.z i))⁻¹*
    (1/2)*r.frame.line₂ (r.z i)*r.frame.height (r.z i)
  refine ⟨u,?_⟩
  have f : seq u = seq v*r.Q*r.start r.c⁻¹*half*r.start r.frame.line₂*
      r.start r.frame.height := rfl
  rw [f,r.traceW,← k]
  have q := times (times (times (h.frozen e) (r.start_bound r.sCinv)) r.q_unit.1) b
  refine q.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [r.normalize] with x hx
  simp only [Pi.mul_apply,Pi.add_apply,Pi.one_apply] at hx ⊢
  have a := congrArg (fun t => t * (seq v x * r.Q x * r.θ x * r.raw j x)) hx
  linarith only [a]

end RealRows
end Run

end
end QS.CoreZero.Orbit
