module

public import QS.Proofs.CoreZeroGainComponents
import QS.Proofs.CoreVariationSecond
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The four magnetic derivatives of the variation system, in a form usable
both at highest order and with their lower terms retained. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def A₁ := r.c⁻¹ * D r.N r.frame.drift₁ + D r.frame.T r.frame.pressure * r.p₁
def A₂ := r.frame.line₁ + D r.frame.T r.frame.pressure * r.p₂
def B₁ := r.c⁻¹ * (dot r.N (D r.b.B r.L) + dot (D r.N r.b.B) r.L) -
  r.frame.A⁻¹ * dot r.b.K r.L
def B₂ := dot r.L (D r.b.B r.L) + dot (D r.L r.b.B) r.L
def flow (X Y : VF) := dot X (D r.b.B Y) - dot (D X r.b.B) Y
def row (Y : VF) := fixed (r.flow r.frame.T Y)*r.tang +
  fixed (r.flow r.N Y)*r.chi + fixed (r.flow r.L Y)*r.eta
def dotV (Y : VF) : Field := fun z => dot (r.b.second z) Y

theorem sA₁ : r.frame.Smooth r.A₁ :=
  (r.sCinv.mul (r.frame.dir r.frame.sD₁ r.frame.sN)).add
    ((r.frame.dir r.frame.sPressure r.frame.sT).mul r.sP₁)

theorem sA₂ : r.frame.Smooth r.A₂ := r.frame.sLine₁.add
  ((r.frame.dir r.frame.sPressure r.frame.sT).mul r.sP₂)

theorem sB₁ : r.frame.Smooth r.B₁ :=
  (r.sCinv.mul ((r.frame.prod r.frame.sN (r.frame.dir r.frame.sL r.frame.sB)).add
    (r.frame.prod (r.frame.dir r.frame.sB r.frame.sN) r.frame.sL))).sub
      ((r.frame.sA.inv (fun _ hx => r.frame.A_ne hx)).mul (r.frame.prod r.frame.sK r.frame.sL))

theorem sB₂ : r.frame.Smooth r.B₂ :=
  (r.frame.prod r.frame.sL (r.frame.dir r.frame.sL r.frame.sB)).add
    (r.frame.prod (r.frame.dir r.frame.sB r.frame.sL) r.frame.sL)

theorem sFlow {X Y : VF} (h : r.frame.Smooth X) (k : r.frame.Smooth Y) :
    r.frame.Smooth (r.flow X Y) :=
  (r.frame.prod h (r.frame.dir k r.frame.sB)).sub (r.frame.prod (r.frame.dir r.frame.sB h) k)

theorem ordRow {Y : VF} (h : r.frame.Smooth Y) : r.Order 0 (r.row Y) :=
  ((r.ordT.mul (r.fixed_sm (r.sFlow r.frame.sT h))).add
    (r.ordV.mul (r.fixed_sm (r.sFlow r.frame.sN h)))).add
      (r.ordW.mul (r.fixed_sm (r.sFlow r.frame.sL h)))

theorem equationU : r.same (r.d r.phi)
    (fixed r.c*r.chi + fixed r.A₁*r.phi + fixed r.A₂*r.psi) := by
  intro z _ x hx
  have e : r.d r.phi z x =
      fderiv ℝ r.frame.drift₁ x (r.b.departure z x) +
        fderiv ℝ r.frame.pressure x (r.b.second z x) :=
    r.hw.setting.vard_eq _ _ (r.hw.within hx.1)
  rw [e,r.expandU z hx,r.expandV z hx]
  have v : fderiv ℝ r.frame.pressure x (r.L x) = 0 := r.frame.no_vertical hx
  change _ = r.c x*r.chi z x + r.A₁ x*r.phi z x + r.A₂ x*r.psi z x
  have c : fderiv ℝ r.frame.pressure x (r.N x) = r.c x := rfl
  have d : fderiv ℝ r.frame.drift₁ x (r.L x) = r.frame.line₁ x := rfl
  simp only [A₁,A₂,Pi.mul_apply,Pi.add_apply,Pi.inv_apply,tang,fixed,D,map_add,
    map_smul,smul_eq_mul,v,c,d]
  ring

theorem equationZ : r.same (r.d r.psi)
    (r.eta + fixed r.B₁*r.phi + fixed r.B₂*r.psi) := by
  intro z hz x hx
  have t : r.d r.psi z x = inner ℝ (r.b.departure z x) (D r.b.B r.L x) +
      inner ℝ (D r.b.B (r.b.departure z) x) (r.L x) :=
    r.frame.d_dot r.b.B (r.section_sm r.smDeparture hz) r.frame.sL hx
  have e : D r.b.B (r.b.departure z) x = fderiv ℝ r.b.B x (r.b.departure z x) +
      r.b.second z x - (r.phi z x/r.frame.A x) • r.b.K x :=
    r.hw.setting.fderiv_varU_field _ _ (r.hw.within hx.1)
  rw [t,e,r.expandU z hx]
  change _ = inner ℝ (r.b.second z x) (r.L x) + r.B₁ x*r.phi z x + r.B₂ x*r.psi z x
  simp only [B₁,B₂,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.inv_apply,dot,D,
    map_add,map_smul,inner_add_left,inner_sub_left,real_inner_smul_left,div_eq_mul_inv]
  ring

theorem equationV {Y : VF} (h : r.frame.Smooth Y) :
    r.same (r.d (r.dotV Y) + act Y r.phi) (r.row Y) := by
  intro z hz x hx
  have t : r.d (r.dotV Y) z x = inner ℝ (r.b.second z x) (D r.b.B Y x) +
      inner ℝ (D r.b.B (r.b.second z) x) (Y x) :=
    r.frame.d_dot r.b.B (r.section_sm r.smSecond hz) h hx
  have e : D r.b.B (r.b.second z) x = -fderiv ℝ r.b.B x (r.b.second z x) -
      gradient (r.phi z) x := r.hw.setting.fderiv_varV_field _ _ (r.hw.within hx.1)
  change r.d (r.dotV Y) z x + fderiv ℝ (r.phi z) x (Y x) = _
  rw [t,e,r.expandV z hx,fderiv_eq_inner_gradient]
  simp only [row,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,fixed,flow,dot,D,map_add,map_smul,
    inner_add_left,inner_sub_left,inner_neg_left,real_inner_smul_left]
  ring

theorem ordDU : r.Order 0 (r.d r.phi) :=
  (((r.ordV.mul (r.fixed_sm r.sC)).add (r.ordU.mul (r.fixed_sm r.sA₁))).add
    (r.ordZ.mul (r.fixed_sm r.sA₂))).eq (smAct r.frame.sB r.ordU.sm)
      (fun z hz => (r.equationU z hz).symm)

theorem ordDZ : r.Order 0 (r.d r.psi) :=
  ((r.ordW.add (r.ordU.mul (r.fixed_sm r.sB₁))).add
    (r.ordZ.mul (r.fixed_sm r.sB₂))).eq (smAct r.frame.sB r.ordZ.sm)
      (fun z hz => (r.equationZ z hz).symm)

theorem ordDV : r.Order 0 (r.d r.chi + act r.N r.phi) :=
  (r.ordRow r.frame.sN).eq
    ((smAct r.frame.sB r.ordV.sm).add (smAct r.frame.sN r.ordU.sm))
    (fun z hz => (r.equationV r.frame.sN z hz).symm)

theorem ordDW : r.Order 0 (r.d r.eta + act r.L r.phi) :=
  (r.ordRow r.frame.sL).eq
    ((smAct r.frame.sB r.ordW.sm).add (smAct r.frame.sL r.ordU.sm))
    (fun z hz => (r.equationV r.frame.sL z hz).symm)

end Run

end
end QS.CoreZero.Orbit
