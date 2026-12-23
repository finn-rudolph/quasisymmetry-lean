module

public import QS.Proofs.CoreZeroGainFreeze
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! The covector projecting the unprojected velocity onto the
binormal component of the first variation. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background CoreVariation

noncomputable section

variable (c : Frame)

def ratioL := dot c.L c.b.K / c.A
def P := c.L - c.ratioL • c.b.B

theorem sRatioL : c.Smooth c.ratioL :=
  (c.prod c.sL c.sK).div c.sA fun _ hx => c.A_ne hx

theorem sP : c.Smooth c.P := c.sL.sub (c.sRatioL.smul c.sB)

theorem project (z : E3) {x : E3} (hx : x ∈ c.patch) :
    inner ℝ (c.P x) (c.b.K x - fit c.b.K z x) =
      inner ℝ (c.b.departure z x) (c.L x) := by
  have h : c.A x ≠ 0 := c.A_ne hx
  change inner ℝ (c.L x - c.ratioL x • c.b.B x) _ = _
  simp only [ratioL,dot,A,Pi.div_apply,departure,varU,CoreVariation.coeff,fit,
    inner_sub_left,inner_sub_right,real_inner_smul_left,angularPairing] at h ⊢
  rw [real_inner_comm (c.b.K x) (c.L x),real_inner_comm (rotationField _ _ x) (c.L x)]
  field_simp
  ring

namespace JetCost

variable {c} {g : Scalar}

theorem ratio (h : c.JetCost g) : c.Tiny g (D c.b.K c.ratioL) := by
  have k := h.turn_of c.sK (fun _ _ => rfl)
  have l : c.Tiny g (D c.b.K (dot c.L c.b.K)) :=
    ((k.inner' c.sL).add (h.L.inner c.sK)).congr
      fun _ hx => (c.tdot c.sL c.sK hx).symm
  have w : c.Tiny g (D c.b.K c.A) :=
    ((k.inner' c.sB).add ((h.turn_of c.sB c.B_exact).inner c.sK)).congr
      fun _ hx => (c.tdot c.sB c.sK hx).symm
  have e : EqOn (c.ratioL*c.A) (dot c.L c.b.K) c.patch :=
    fun _ hx => div_mul_cancel₀ _ (c.A_ne hx)
  refine ((l.sub (w.scale c.sRatioL)).scale (c.sA.inv (fun _ hx => c.A_ne hx))).congr ?_
  intro x hx
  have d := c.d_eq c.b.K e hx
  rw [c.d_mul _ c.sRatioL c.sA hx] at d
  change (c.A x)⁻¹ * (D c.b.K (dot c.L c.b.K) x - c.ratioL x * D c.b.K c.A x) = D c.b.K c.ratioL x
  rw [← d]
  field_simp [c.A_ne hx]
  ring

theorem projected (h : c.JetCost g) : c.Tiny g (c.turn c.P) := by
  have t : c.Tiny g (c.turn (c.ratioL • c.b.B)) :=
    (((h.turn_of c.sB c.B_exact).scale c.sRatioL).add (h.ratio.smul c.sB)).congr
      fun _ hx => (c.tscale c.sRatioL c.sB hx).symm
  refine (h.L.sub t).congr ?_
  intro x hx
  have e := c.d_diff c.b.K c.sL (c.sRatioL.smul c.sB) x hx
  simp only [turn,P,Pi.sub_apply,e,cross_sub_right']
  module

theorem bracketP (h : c.JetCost g) : c.Tiny g (bracket c.b.K c.P) := by
  refine (h.projected.sub (h.skew.eval c.sP)).congr ?_
  intro x _
  simp only [bracket,turn,Pi.sub_apply,c.loss_eq x c.P]
  module

end JetCost
end
end QS.CoreZero.Frame
