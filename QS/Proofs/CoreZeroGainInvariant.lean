module

public import QS.Proofs.CoreZeroGainTwist
import QS.Proofs.CoreVariationSecond
import QS.Proofs.CoreVariationSixth
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AngularDefectCurrent
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Scalar factors in the real pressure relation. We compare the two
differentiated invariants separately, with no quotient by Y(DH). -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

variable (c : Frame) {x : E3}

def pressure := totalPressure c.b.B c.b.p
def normalForce := D c.N c.pressure
def drift₁ := driftH c.b.B c.b.p
def drift₂ := drift2H c.b.B c.b.p
def line₁ := D c.L c.drift₁
def line₂ := D c.L c.drift₂

theorem sPressure : c.Smooth c.pressure :=
  c.hw.setting.H_smooth.mono (fun _ h => c.hw.within h.1)

theorem sForce : c.Smooth c.normalForce := c.dir c.sPressure c.sN
theorem sD₁ : c.Smooth c.drift₁ := c.dir c.sPressure c.sB
theorem sD₂ : c.Smooth c.drift₂ := c.dir c.sD₁ c.sB
theorem sLine₁ : c.Smooth c.line₁ := c.dir c.sD₁ c.sL
theorem sLine₂ : c.Smooth c.line₂ := c.dir c.sD₂ c.sL

theorem first_invariant : EqOn (D c.b.K c.drift₁) (fun _ => 0) c.patch :=
  fun _ h => c.hw.setting.driftH_killed (c.hw.within h.1)

theorem second_invariant : EqOn (D c.b.K c.drift₂) (fun _ => 0) c.patch := by
  intro x hx
  change D c.b.K (D c.b.B c.drift₁) x = 0
  have e := c.commute c.sK c.sB c.sD₁ hx
  rw [c.d_eq c.b.B c.first_invariant hx] at e
  simp only [D,bracket,Pi.sub_apply,show fderiv ℝ c.b.B x (c.b.K x) = fderiv ℝ c.b.K x (c.b.B x) from c.B_exact hx,sub_self] at e
  simpa [D] using e

theorem force_identity (hx : x ∈ c.patch) {v : E3} (h : inner ℝ (c.b.B x) v = 0) :
    inner ℝ (fieldCurvature c.b.B x) v =
      (strengthSq c.b.B x)⁻¹ * fderiv ℝ c.pressure x v := by
  rw [Axial.fieldCurvature_eq_general (c.df c.sB hx)
    (c.b.fill.equilibrium.nonzero _ (c.sub hx)),c.hw.setting.field_accel (c.hw.within hx.1),
    inner_sub_left,real_inner_smul_left,real_inner_smul_left,h,mul_zero,sub_zero,
    fderiv_eq_inner_gradient]
  rfl

theorem force_ne (hx : x ∈ c.patch) : c.normalForce x ≠ 0 := by
  have t := c.force_identity hx (v := c.N x) (c.normal_orth hx)
  intro h
  change inner ℝ _ _ = _ * c.normalForce x at t
  have d : fieldCurvature c.b.B x = ‖fieldCurvature c.b.B x‖ • c.N x :=
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx.2) _).symm
  conv_lhs at t => rw [d,real_inner_smul_left,c.NN hx,mul_one]
  rw [h,mul_zero] at t
  exact hx.2 (norm_eq_zero.mp t)

theorem no_vertical : EqOn (D c.L c.pressure) (fun _ => 0) c.patch := by
  intro x hx
  have e := c.force_identity hx (v := c.L x) (c.binormal_orth hx)
  have u : inner ℝ (fieldCurvature c.b.B x) (c.L x) = 0 := by
    rw [show fieldCurvature c.b.B x = ‖fieldCurvature c.b.B x‖ • c.N x from
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx.2) _).symm,real_inner_smul_left,
      real_inner_comm (c.L x) (c.N x),show inner ℝ (c.L x) (c.N x) = 0 from c.orth x,
      mul_zero]
  rw [u] at e
  exact (mul_eq_zero.mp e.symm).resolve_left
    (inv_ne_zero (c.b.fill.equilibrium.strengthSq_pos (c.sub hx)).ne')

theorem first_line (i : ℕ) : c.line₁ (c.p i) = c.normalForce (c.p i) * c.coupling (c.p i) := by
  have h := c.mem i
  have t : D c.T c.pressure (c.p i) = 0 := by
    change fderiv ℝ c.pressure (c.p i) (‖c.b.B (c.p i)‖⁻¹ • c.b.B (c.p i)) = 0
    rw [map_smul,show fderiv ℝ c.pressure (c.p i) (c.b.B (c.p i)) = 0 from c.hc.action i,
      smul_zero]
  have e := c.commute c.sL c.sB c.sPressure h
  rw [c.d_eq c.b.B c.no_vertical h,show D c.b.B (fun _ => (0:ℝ)) (c.p i) = 0 by simp [D],
    sub_zero,c.proj h (bracket c.L c.b.B) c.pressure,t,c.no_vertical h] at e
  simp only [mul_zero,zero_add,add_zero] at e
  change D c.L (D c.b.B c.pressure) (c.p i) = D c.N c.pressure (c.p i) *
    inner ℝ (c.N (c.p i)) (bracket c.L c.b.B (c.p i))
  rw [e,mul_comm,real_inner_comm]
  rfl

namespace JetCost

variable {c} {g : Scalar}

theorem bracketN (h : c.JetCost g) : c.Tiny g (bracket c.b.K c.N) := by
  refine (h.N.sub (h.skew.eval c.sN)).congr ?_
  intro x _
  simp only [bracket,turn,Pi.sub_apply,c.loss_eq x c.N]
  module

theorem force (h : c.JetCost g) : c.Tiny g (D c.b.K c.normalForce) := by
  refine (h.bracketN.dir c.sPressure).congr ?_
  intro x hx
  have e := c.commute c.sK c.sN c.sPressure hx
  have u : EqOn (D c.b.K c.pressure) (fun _ => (0 : ℝ)) c.patch :=
    fun _ hy => c.hw.setting.H_killed (c.hw.within hy.1)
  rw [c.d_eq c.N u hx,show D c.N (fun _ => (0:ℝ)) x = 0 by simp [D],sub_zero] at e
  exact e.symm

theorem drift2 (h : c.JetCost g) : c.Tiny g (D c.b.K c.line₂) :=
  h.invariantD c.sD₂ c.second_invariant

theorem height (h : c.JetCost g) : c.Tiny g (D c.b.K c.height) := by
  have k := h.turn_of c.sK (fun _ _ => rfl)
  exact ((k.inner' c.sT).add (h.T.inner c.sK)).congr
    fun _ hx => (c.tdot c.sT c.sK hx).symm

end JetCost

end
end QS.CoreZero.Frame
