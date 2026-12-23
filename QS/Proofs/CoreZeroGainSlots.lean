module

public import QS.Proofs.CoreZeroGainTwist
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Reconstruction of all Hessian slots from two shear components,
the real binormal entry, the primitive gradient and the skew error. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (c : Frame)

structure Tests (g : Scalar) : Prop where
  gradient : c.test (fderiv ℝ c.b.Ψ) =O[atTop] g
  skew : c.test c.loss =O[atTop] g
  real : c.test (D c.L c.v) =O[atTop] g
  shear : c.test (CoreZero.shear c.b.B) =O[atTop] g

namespace Tests

variable {c} {g : Scalar} (h : c.Tests g) {X Y : VF}

include h

theorem dΨ (s : c.Smooth X) : c.test (D X c.b.Ψ) =O[atTop] g :=
  c.apply_bound h.gradient s

theorem normal : c.test (dot c.b.K c.N) =O[atTop] g := by
  have e : EqOn (dot c.b.K c.N) (c.speed⁻¹ * c.v) c.patch := by
    intro x hx
    rw [Pi.mul_apply,Pi.inv_apply,c.v_eq hx,inv_mul_cancel_left₀ (c.speed_ne hx)]
  rw [c.test_eq e]
  exact c.prod_bound (c.sSpeed.inv fun _ hx => c.speed_ne hx) (h.dΨ c.sL)

theorem binormal : c.test (dot c.b.K c.L) =O[atTop] g := by
  have e : EqOn (dot c.b.K c.L) ((-c.speed⁻¹) * c.u) c.patch := by
    intro x hx
    rw [Pi.mul_apply,Pi.neg_apply,Pi.inv_apply,c.u_eq hx,neg_mul_neg,
      inv_mul_cancel_left₀ (c.speed_ne hx)]
  rw [c.test_eq e]
  exact c.prod_bound (c.sSpeed.inv fun _ hx => c.speed_ne hx).neg (h.dΨ c.sN)

theorem loss (s : c.Smooth X) (t : c.Smooth Y) : c.test (c.lossEntry X Y) =O[atTop] g :=
  c.inner_bound t (c.apply_bound h.skew s)

theorem drift (s : c.Smooth X) (t : c.Smooth Y) (b : c.test (dot c.b.K Y) =O[atTop] g) :
    c.test (c.drift X Y) =O[atTop] g := by
  have d := c.prod_bound (c.dir c.sSpeed s) b
  have e := c.prod_bound (c.prod c.sN (c.dir t s)) (h.dΨ c.sL)
  have f := c.prod_bound (c.prod c.sL (c.dir t s)) (h.dΨ c.sN)
  unfold Frame.drift
  rw [mul_comm c.v,mul_comm c.u]
  exact (d.add e).sub f

theorem errR : c.test c.errR =O[atTop] g :=
  ((h.drift c.sN c.sN h.normal).sub (h.drift c.sL c.sL h.binormal)).add
    (c.prod_bound (f := c.lossEntry c.N c.N - c.lossEntry c.L c.L) c.sSpeed
      ((h.loss c.sN c.sN).sub (h.loss c.sL c.sL)))

theorem errI : c.test c.errI =O[atTop] g :=
  ((h.drift c.sN c.sL h.binormal).add (h.drift c.sL c.sN h.normal)).add
    (c.prod_bound (f := c.lossEntry c.N c.L + c.lossEntry c.L c.N) c.sSpeed
      ((h.loss c.sN c.sL).add (h.loss c.sL c.sN)))

theorem parts : c.test c.hR =O[atTop] g ∧ c.test c.hI =O[atTop] g := by
  have a : c.test c.rePart =O[atTop] g := by
    refine IsBigO.trans (IsBigO.of_bound' (Eventually.of_forall fun i => ?_)) h.shear
    simpa [test,CoreZero.shear,Real.norm_eq_abs,rePart,dot,D,N,L] using
      Complex.abs_re_le_norm (CoreZero.shear c.b.B (c.p i))
  have b : c.test c.imPart =O[atTop] g := by
    refine IsBigO.trans (IsBigO.of_bound' (Eventually.of_forall fun i => ?_)) h.shear
    simpa [test,CoreZero.shear,Real.norm_eq_abs,imPart,dot,D,N,L] using
      Complex.abs_im_le_norm (CoreZero.shear c.b.B (c.p i))
  exact ⟨c.prod_bound c.sHeight a,c.prod_bound c.sHeight b⟩

theorem nn : c.test (D c.N c.u) =O[atTop] g := by
  have e : EqOn (D c.N c.u) (c.hI + D c.L c.v - c.errI) c.patch := by
    intro x hx
    simp only [Pi.sub_apply,Pi.add_apply]
    linear_combination -(c.rowI hx)
  rw [c.test_eq e]
  exact (h.parts.2.add h.real).sub h.errI

theorem nl : c.test (D c.N c.v) =O[atTop] g := by
  have e : EqOn (D c.N c.v)
      ((fun _ => (2:ℝ)⁻¹)*(c.errR - c.hR + c.twist)) c.patch := by
    intro x hx
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
    linear_combination (c.rowR hx)/2 + (c.rowT hx)/2
  rw [c.test_eq e]
  exact c.prod_bound contDiffOn_const ((h.errR.sub h.parts.1).add (h.dΨ (c.sBracket c.sN c.sL)))

theorem ln : c.test (D c.L c.u) =O[atTop] g := by
  have e : EqOn (D c.L c.u) (D c.N c.v - c.twist) c.patch :=
    fun _ hx => by rw [Pi.sub_apply,← c.rowT hx,sub_sub_cancel]
  rw [c.test_eq e]
  exact h.nl.sub (h.dΨ (c.sBracket c.sN c.sL))

theorem tangent (s : c.Smooth X) : c.test (D c.T (D X c.b.Ψ)) =O[atTop] g := by
  have e : EqOn (D c.T (D X c.b.Ψ)) (D (bracket c.T X) c.b.Ψ) c.patch := by
    intro x hx
    rw [← c.commute c.sT s c.sΨ hx,c.d_eq X (v := fun _ => (0:ℝ))
      (fun _ hy => c.t_eq hy) hx]
    simp [D]
  rw [c.test_eq e]
  exact h.dΨ (c.sBracket c.sT s)

omit h in
theorem from_components {f : RF} (a : c.test (D c.T f) =O[atTop] g)
    (b : c.test (D c.N f) =O[atTop] g) (d : c.test (D c.L f) =O[atTop] g) (s : c.Smooth X) :
    c.test (D X f) =O[atTop] g := by
  have e : EqOn (D X f) (dot X c.T * D c.T f + dot X c.N * D c.N f +
      dot X c.L * D c.L f) c.patch := fun _ hx => c.proj hx _ _
  rw [c.test_eq e]
  exact ((c.prod_bound (c.prod s c.sT) a).add
    (c.prod_bound (c.prod s c.sN) b)).add (c.prod_bound (c.prod s c.sL) d)

theorem second (s : c.Smooth X) (t : c.Smooth Y) :
    c.test (D X (D Y c.b.Ψ)) =O[atTop] g := by
  have du := from_components (f := c.u) (h.tangent c.sN) h.nn h.ln s
  have dv := from_components (f := c.v) (h.tangent c.sL) h.nl h.real s
  have e : EqOn (D Y c.b.Ψ) (dot Y c.N * c.u + dot Y c.L * c.v) c.patch :=
    fun _ hx => c.transverse hx _
  have d : EqOn (D X (D Y c.b.Ψ))
      (dot Y c.N * D X c.u + c.u * D X (dot Y c.N) +
      (dot Y c.L * D X c.v + c.v * D X (dot Y c.L))) c.patch := by
    intro x hx
    rw [c.d_eq X e hx,c.d_add (f := dot Y c.N * c.u) (g := dot Y c.L * c.v) X ((c.prod t c.sN).mul c.su) ((c.prod t c.sL).mul c.sv) hx,
      c.d_mul X (c.prod t c.sN) c.su hx,c.d_mul X (c.prod t c.sL) c.sv hx]
    simp only [Pi.add_apply,Pi.mul_apply]
    ring
  rw [c.test_eq d,mul_comm c.u (D X _),mul_comm c.v (D X _)]
  exact ((c.prod_bound (c.prod t c.sN) du).add (c.prod_bound (c.dir (c.prod t c.sN) s)
    (h.dΨ c.sN))).add ((c.prod_bound (c.prod t c.sL) dv).add
      (c.prod_bound (c.dir (c.prod t c.sL) s) (h.dΨ c.sL)))

end Tests
end
end QS.CoreZero.Frame
