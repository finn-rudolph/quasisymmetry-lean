module

public import QS.Proofs.CoreZeroGainInvariant
public import QS.Proofs.CoreZeroGainScales
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compare coefficients with the initial phase at cost M₄.
As all higher jets are absolutely bounded this cost may be charged
to the lower rows even when the shear is arbitrarily small. -/

@[expose] public section

namespace QS.CoreZero.Orbit.Run

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (r : Run)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Uniform bound obtained from a bound on every choice of phases.
The scale is constant on each orbit and may vanish. -/
omit [NormedSpace ℝ E] in
theorem uniform {f : ℕ → ℝ → E} {s : Seq} (c : ∀ i, ContinuousOn (f i) time)
    (b : ∀ t, Phases t → (fun i => f i (t i)) =O[atTop] (fun i => (s i : ℂ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ t ∈ time, ‖f i t‖ ≤ C*‖s i‖ := by
  choose t ht top using fun i => isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr period_pos.le) (c i).norm
  obtain ⟨C,h,k⟩ := (b t ht).exists_pos
  refine ⟨C,h,?_⟩
  filter_upwards [k.bound] with i hi v hv
  rw [Complex.norm_real] at hi
  exact (top i hv).trans hi

def Steady (f : E3 → E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ v ∈ time,
    ‖f (r.sample i v) - f (r.z i)‖ ≤ C * r.mass 4 i

theorem steady {f : E3 → E} (s : r.frame.Smooth f)
    (h : ∀ t (ht : Phases t), (r.alt t ht).test (D r.b.K f) =O[atTop]
      (fun i => (r.mass 4 i : ℂ))) : r.Steady f := by
  have hu (i) : r.z i ∈ r.b.U := (r.hw.within (r.hz.base i)).1
  have c (i) : ContinuousOn (D r.b.K f ∘ r.sample i) time :=
    (r.frame.dir s r.frame.sK).continuousOn.comp
      (r.b.core.extended.action.continuous_orbit (hu i)).continuousOn (fun _ => r.point i)
  obtain ⟨C,p,k⟩ := uniform (s := r.mass 4) c h
  refine ⟨C*period,mul_pos p period_pos,?_⟩
  filter_upwards [k] with i hi v hv
  have d (x) (hx : x ∈ time) :
      HasDerivWithinAt (f ∘ r.sample i) ((D r.b.K f ∘ r.sample i) x) time x :=
    ((r.frame.df s (r.point i hx)).hasFDerivAt.comp_hasDerivAt x
      (r.b.core.extended.action.velocity _ (hu i) x)).hasDerivWithinAt
  have e := (convex_Icc (0:ℝ) period).norm_image_sub_le_of_norm_hasDerivWithin_le
    d hi (left_mem_Icc.mpr period_pos.le) hv
  simp only [Function.comp_apply,r.at_zero,sub_zero,Real.norm_of_nonneg hv.1,
    Real.norm_of_nonneg (r.positive 4 i)] at e
  exact e.trans (by
    rw [mul_right_comm C period]
    exact mul_le_mul_of_nonneg_left hv.2 (mul_nonneg p.le (r.positive _ _)))

theorem steady_shear : r.Steady (shear r.b.B) := by
  let c := r.frame
  have a : c.Smooth (shear r.b.B) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn c.sRe).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn c.sIm))
  exact r.steady a fun _ ht => (r.cost ht).spinBound.val

theorem steady_binormal : r.Steady r.twist :=
  r.steady (r.frame.dir r.frame.sv r.frame.sL) fun _ ht => (r.cost ht).slot_rate

theorem steady_force : r.Steady r.frame.normalForce :=
  r.steady r.frame.sForce fun _ ht => (r.cost ht).force.val

theorem steady_height : r.Steady r.frame.height :=
  r.steady r.frame.sHeight fun _ ht => (r.cost ht).height.val

theorem steady_line₂ : r.Steady r.frame.line₂ :=
  r.steady r.frame.sLine₂ fun _ ht => (r.cost ht).drift2.val

theorem coupling_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ t ∈ time,
      |r.twist (r.sample i t) +
        r.frame.height (r.sample i t) * r.frame.coupling (r.sample i t)| ≤ C*r.mass 4 i := by
  let f := r.twist + r.frame.height * r.frame.coupling
  have s : r.frame.Smooth f :=
    (r.frame.dir r.frame.sv r.frame.sL).add (r.frame.sHeight.mul r.frame.sCoupling)
  obtain ⟨C,p,k⟩ := uniform (s := r.mass 4) (r.cont s) (fun _ ht => (r.cost ht).relative)
  refine ⟨C,p,?_⟩
  filter_upwards [k] with i hi t ht
  have a := hi t ht
  rw [Real.norm_of_nonneg (r.positive _ _)] at a
  exact a

end
end QS.CoreZero.Orbit.Run
