module

public import QS.Proofs.CoreZeroGainCommutation
public import QS.Proofs.CoreZeroGainProjection
public import QS.Proofs.CoreZeroGainEvaluation
import QS.Proofs.AngularDefectFlow
import QS.Proofs.CoreZeroTaylor
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! Evaluation of the bracket estimates at the actual fit parameters. -/

@[expose] public section

namespace QS.CoreZero.Orbit.Run

open Set Filter Topology Asymptotics CoreVariation Background
open scoped ContDiff

noncomputable section

variable (r : Run)

theorem m_le {n m : ℕ} (h : n ≤ m) :
    seq (r.mass n) =O[Cylinder.sweep] seq (r.mass m) := by
  apply isBigO_of_le
  intro v
  simp only [seq,Real.norm_of_nonneg (r.positive _ _)]
  exact r.mono _ _ h _

theorem good {X : VF} (s : r.frame.Smooth X)
    (b : ∀ t (ht : Phases t), (r.alt t ht).Tiny (fun i => (r.mass 4 i : ℂ))
      (bracket r.b.K X)) {m : ℕ} (h : 4 ≤ m) : r.Good (seq (r.mass m)) X := by
  have y := r.frame.sBracket r.frame.sK s
  have c (i) : ContinuousOn (bracket r.b.K X ∘ r.sample i) time :=
    y.continuousOn.comp (r.b.core.extended.action.continuous_orbit
      (r.hw.within (r.hz.base i)).1).continuousOn (fun _ => r.point i)
  obtain ⟨C,p,k⟩ := uniform (s := r.mass 4) c (fun t ht => (b t ht).val)
  refine ⟨s,fun i => ?_⟩
  apply Cost.scale _ (r.m_le h)
  apply IsBigO.of_bound C
  apply Cylinder.whole_period.mpr
  filter_upwards [k] with n hn t ht
  exact (PiLp.norm_apply_le _ i).trans (hn t ht)

theorem goodN {m} (h : 4 ≤ m) : r.Good (seq (r.mass m)) r.N :=
  r.good r.frame.sN (fun _ ht => (r.cost ht).bracketN) h

theorem goodL {m} (h : 4 ≤ m) : r.Good (seq (r.mass m)) r.L :=
  r.good r.frame.sL (fun _ ht => (r.cost ht).bracketL) h

theorem goodP {m} (h : 4 ≤ m) : r.Good (seq (r.mass m)) r.frame.P :=
  r.good r.frame.sP (fun _ ht => (r.cost ht).bracketP) h

theorem sm_turn {P : VF} (h : r.frame.Smooth P) : r.Sm (r.turning (fixed P)) := by
  have a : r.Sm (fun z _ => fitAxis r.b.K z) :=
    r.hw.axis.comp contDiffOn_fst (fun _ hp => hp.1.1)
  exact (r.fixed_sm (r.frame.dir h r.frame.sK)).sub (contDiffOn_cross a (r.fixed_sm h))

theorem turn_cost {m} (h : 4 ≤ m) (i : Fin 3) :
    r.Cost (seq (r.mass m)) (coordinate (r.turning (fixed r.frame.P)) i) := by
  let g : Field := fun z x => fderiv ℝ (r.b.err z) x (r.frame.P x) i
  have e : r.Cost (seq (r.mass m)) g := by
    obtain ⟨C,p,k⟩ := r.recover (m := m) (n := 1) (by omega)
    obtain ⟨B,s,l⟩ := IsBigO.exists_pos (r.bounded (r.fixed_sm r.frame.sP))
    apply IsBigO.of_bound (C*B)
    apply Cylinder.whole_period.mpr
    filter_upwards [k,Cylinder.whole_period.mp l.bound] with j hj hl t ht
    have a : ‖r.frame.P (r.sample j t)‖ ≤ B := by
      have y := hl t ht
      rw [Pi.one_apply,norm_one,mul_one] at y
      exact y
    have b := hj t
    rw [norm_iteratedFDeriv_one] at b
    change ‖fderiv ℝ (r.b.err (r.z j)) (r.sample j t) (r.frame.P (r.sample j t)) i‖ ≤
      C*B*‖r.mass m j‖
    rw [Real.norm_of_nonneg (r.positive _ _),mul_right_comm]
    exact (PiLp.norm_apply_le _ i).trans (((fderiv ℝ (r.b.err (r.z j)) (r.sample j t)).le_opNorm _).trans
      (mul_le_mul b a (norm_nonneg _) (mul_nonneg p (r.positive _ _))))
  refine (((r.goodP h).small i).add e).change ?_
  intro z _ x hx
  have d := (contDiff_rot (fitOrigin r.b.K z) (fitAxis r.b.K z)).differentiable
    (by simp) x
  have w : bracket r.b.K r.frame.P x + fderiv ℝ (r.b.err z) x (r.frame.P x) =
      r.turning (fixed r.frame.P) z x := by
    have e : fderiv ℝ (r.b.err z) x = fderiv ℝ r.b.K x -
        fderiv ℝ (rotationField (fitOrigin r.b.K z) (fitAxis r.b.K z)) x :=
      fderiv_sub (r.frame.df r.frame.sK hx) d
    rw [e]
    simp only [bracket,Pi.sub_apply,D, sub_apply,fderiv_rot_apply,turning,fixed,Background.spin]
    module
  exact congrArg (fun v : E3 => v i) w

end
end QS.CoreZero.Orbit.Run
