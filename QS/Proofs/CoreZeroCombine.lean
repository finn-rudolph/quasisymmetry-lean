module

public import QS.Proofs.CoreZeroFixed
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combine the two real rows. With the transverse frame orthogonal to B, the exact multiplier in
the commuted equation is i |B|, and the same multiplier works for its L derivative. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (c : Frame)

def joinParts (f k : RF) (x : E3) : ℂ := ↑(f x) + Complex.I * ↑(k x)

theorem join_dir {f k : RF} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hk : DifferentiableAt ℝ k x) (w : E3) :
    fderiv ℝ (joinParts f k) x w = ↑(fderiv ℝ f x w) + Complex.I * ↑(fderiv ℝ k x w) := by
  have r := Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have i := Complex.ofRealCLM.hasFDerivAt.comp x hk.hasFDerivAt
  change fderiv ℝ (fun u => (Complex.ofRealCLM ∘ f) u +
    Complex.I * (Complex.ofRealCLM ∘ k) u) x w = _
  rw [fderiv_fun_add r.differentiableAt (i.differentiableAt.const_mul _),
    fderiv_const_mul i.differentiableAt, r.fderiv, i.fderiv, add_apply, smul_apply]
  rfl

variable {x : E3}

theorem first_shear (hx : x ∈ c.patch) (w : E3) :
    fderiv ℝ (shear c.b.B) x w =
      ↑(fderiv ℝ c.rePart x w) + Complex.I * ↑(fderiv ℝ c.imPart x w) :=
  join_dir (c.df c.sRe hx) (c.df c.sIm hx) w

theorem second_shear (hx : x ∈ c.patch) (X : VF) :
    fderiv ℝ (fun y => fderiv ℝ (shear c.b.B) y (X x)) x (c.L x) =
      ↑(c.atL X c.rePart x) + Complex.I * ↑(c.atL X c.imPart x) := by
  let v : VF := fun _ => X x
  have hv : c.Smooth v := contDiffOn_const
  have e : (fun y => fderiv ℝ (shear c.b.B) y (X x)) =ᶠ[𝓝 x]
      joinParts (D v c.rePart) (D v c.imPart) :=
    by filter_upwards [c.op.mem_nhds hx] with y hy using c.first_shear hy (X x)
  rw [e.fderiv_eq, join_dir (c.df (c.dir c.sRe hv) hx) (c.df (c.dir c.sIm hv) hx)]
  have fix (f : RF) (hf : c.Smooth f) :
      fderiv ℝ (D v f) x (c.L x) = c.atL X f x := by
    change D c.L (D v f) x = _
    rw [c.d_D c.L hv hf hx]
    simp [D, v, atL]
  rw [fix c.rePart c.sRe, fix c.imPart c.sIm]

theorem second_current (hx : x ∈ c.patch) (X : VF) :
    hess c.J x (X x) (c.L x) = c.atL X c.J x :=
  (c.sJ.contDiffAt (c.op.mem_nhds hx)).isSymmSndFDerivAt (by simp) _ _

def coeff (j : ℕ) : ℂ := Complex.I * ↑(c.speed (c.p j))
def experiment (v : Amplitudes) := c.b.trial c.p v

variable (v : Amplitudes)

include v in
theorem tangent_zero (j : ℕ) : D c.L c.J (c.p j) = 0 := by
  have h := congrFun (c.hc.current_zero c.hw v) j
  exact Complex.ofReal_eq_zero.mp h

theorem first_row :
    (c.experiment v).minus - c.coeff * (c.experiment v).normalD c.J =
    c.test (joinParts c.realResidual c.imagResidual) := by
  funext j
  let x := c.p j
  change fderiv ℝ (shear c.b.B) x (c.N x) - Complex.I * fderiv ℝ (shear c.b.B) x (c.L x) -
    Complex.I * ↑(c.speed x) * ↑(D c.N c.J x) =
    ↑(c.realResidual x) + Complex.I * ↑(c.imagResidual x)
  have hx : x ∈ c.patch := c.mem j
  have hz : D c.L c.J x = 0 := c.tangent_zero v j
  rw [c.first_shear hx, c.first_shear hx]
  simp only [realResidual, imagResidual, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hz, mul_zero,
    add_zero, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  simp only [D]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem second_row :
    (c.experiment v).mixed - c.coeff * (c.experiment v).mixedTrace c.J =
    c.test (joinParts c.secondReal c.secondImag) := by
  funext j
  let x := c.p j
  change fderiv ℝ (fun y => fderiv ℝ (shear c.b.B) y (c.N x)) x (c.L x) -
    Complex.I * fderiv ℝ (fun y => fderiv ℝ (shear c.b.B) y (c.L x)) x (c.L x) -
    Complex.I * ↑(c.speed x) *
      (↑(hess c.J x (c.N x) (c.L x)) + Complex.I * ↑(hess c.J x (c.L x) (c.L x))) =
    ↑(c.secondReal x) + Complex.I * ↑(c.secondImag x)
  have hx : x ∈ c.patch := c.mem j
  rw [c.second_shear hx c.N, c.second_shear hx c.L, c.second_current hx c.N, c.second_current hx c.L]
  simp only [secondReal, secondImag, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

variable {g : Scalar}

theorem join_bound {f k : RF} (hf : c.test f =O[atTop] g) (hk : c.test k =O[atTop] g) :
    c.test (joinParts f k) =O[atTop] g :=
  Scale.add (c.post_bound Complex.ofRealCLM hf) (Scale.imag (c.post_bound Complex.ofRealCLM hk))

theorem take_parts {X : VF}
    (h : (fun j => fderiv ℝ (shear c.b.B) (c.p j) (X (c.p j))) =O[atTop] g) :
    c.test (D X c.rePart) =O[atTop] g ∧ c.test (D X c.imPart) =O[atTop] g := by
  constructor
  · refine IsBigO.trans (IsBigO.of_bound' (Eventually.of_forall fun j => ?_)) h
    have he := Complex.abs_re_le_norm (fderiv ℝ (shear c.b.B) (c.p j) (X (c.p j)))
    rw [c.first_shear (c.mem j)] at he ⊢
    simpa [test, D] using he
  · refine IsBigO.trans (IsBigO.of_bound' (Eventually.of_forall fun j => ?_)) h
    have he := Complex.abs_im_le_norm (fderiv ℝ (shear c.b.B) (c.p j) (X (c.p j)))
    rw [c.first_shear (c.mem j)] at he ⊢
    simpa [test, D] using he

theorem measured (hs : c.s =O[atTop] g)
    (hn : (c.experiment v).y (c.experiment v).N =O[atTop] g)
    (hl : (c.experiment v).z =O[atTop] g) (hj : (c.experiment v).normalD c.J =O[atTop] g) :
    c.Measured g := by
  have a := c.take_parts (X := c.N) hn
  have d := c.take_parts (X := c.L) hl
  refine ⟨hs, a.1, d.1, a.2, d.2, IsBigO.trans (IsBigO.of_bound' ?_) hj, IsBigO.of_bound' ?_⟩
  · exact Eventually.of_forall fun j => (Complex.norm_real (D c.N c.J (c.p j))).symm.le
  · exact Eventually.of_forall fun j => by
      rw [test, Function.comp_apply, c.tangent_zero v, norm_zero]
      exact norm_nonneg _

theorem trace_bounds : (c.experiment v).TraceBounds c.J c.s c.coeff := by
  let k := fun y => Complex.I * ↑(c.speed y)
  have h : ∀ y ∈ c.b.Γ, ContinuousAt k y := fun _ hy => continuousAt_const.mul
    (Complex.continuous_ofReal.continuousAt.comp
      (c.sSpeed.continuousOn.continuousAt (c.op.mem_nhds (c.core hy))))
  have d : ∀ y ∈ c.b.Γ, k y ≠ 0 := fun _ hy =>
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (c.speed_ne (c.core hy)))
  refine ⟨c.hc.regular h, c.hc.unit h d, ?_, ?_⟩
  · rw [c.first_row v]
    exact c.join_bound c.measured_one.real.size c.measured_one.imag.size
  · intro g hs hn hl hj
    have m := c.measured v hs hn hl hj
    rw [c.second_row v]
    exact c.join_bound m.sndReal m.sndImag

end

end QS.CoreZero.Frame
