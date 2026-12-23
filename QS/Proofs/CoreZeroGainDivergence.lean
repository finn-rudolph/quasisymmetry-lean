module

public import QS.Proofs.CoreZeroGainSolenoidal
import QS.Proofs.CoreVariationSecond
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The solenoidal condition on V. The derivative of its tangent
component costs no transverse derivative. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g : Field} {Y : VF} {n : ℕ}

theorem act_add (r : Run) (Y) (h : r.Sm f) (k : r.Sm g) :
    r.same (Orbit.act Y (f+g)) (act Y f+act Y g) :=
  fun _ hz _ hx => r.frame.d_add Y (r.section_sm h hz) (r.section_sm k hz) hx

theorem act_mul (r : Run) (Y) (h : r.Sm f) (k : r.Sm g) :
    r.same (act Y (f*g)) (f*act Y g+act Y f*g) :=
  fun _ hz _ hx => r.frame.d_mul Y (r.section_sm h hz) (r.section_sm k hz) hx

theorem Order.dmul (h : r.Order n f) (d : r.Order n (Orbit.act Y f)) (s : r.frame.Smooth Y)
    (k : r.Sm g) : r.Order n (Orbit.act Y (g*f)) :=
  ((d.mul k).add (h.mul (smAct s k))).eq (smAct s (f := g*f) (k.mul h.sm))
    fun _ hz => (r.act_mul Y k h.sm _ hz).symm

theorem Order.dadd (h : r.Sm f) (k : r.Sm g)
    (d : r.Order n (Orbit.act Y f)) (e : r.Order n (Orbit.act Y g)) (s : r.frame.Smooth Y) :
    r.Order n (Orbit.act Y (f+g)) :=
  (d.add e).eq (smAct s (f := f+g) (h.add k)) fun _ hz => (r.act_add Y h k _ hz).symm

variable (r)

theorem ordDT : r.Order 0 (r.d r.tang) :=
  Order.dadd (r.ordU.mul (r.fixed_sm r.sP₁)).sm (r.ordZ.mul (r.fixed_sm r.sP₂)).sm
    (r.ordU.dmul r.ordDU r.frame.sB (r.fixed_sm r.sP₁))
    (r.ordZ.dmul r.ordDZ r.frame.sB (r.fixed_sm r.sP₂)) r.frame.sB

def sourceV := (fun _ _ => (-1:ℝ))*
  (fixed r.speed⁻¹*r.d r.tang + fixed (divergence r.frame.T)*r.tang +
    fixed (divergence r.N)*r.chi + fixed (divergence r.L)*r.eta)

theorem sourceV_order : r.Order 0 r.sourceV :=
  ((((r.ordDT.mul (r.fixed_sm (r.frame.sSpeed.inv fun _ h => r.frame.speed_ne h))).add
    (r.ordT.mul (r.fixed_sm (r.smDiv r.frame.sT)))).add
    (r.ordV.mul (r.fixed_sm (r.smDiv r.frame.sN)))).add
    (r.ordW.mul (r.fixed_sm (r.smDiv r.frame.sL)))).mul contDiffOn_const

theorem div_equationV : r.same (r.x r.chi+r.y r.eta) r.sourceV := by
  intro z hz x hx
  have e : r.b.second z =ᶠ[𝓝 x] fun y => r.tang z y • r.frame.T y +
      r.chi z y • r.frame.N y + r.eta z y • r.frame.L y :=
    (r.frame.op.eventually_mem hx).mono fun _ h => r.expandV z h
  have a := r.frame.df (r.section_sm r.ordT.sm hz) hx
  have b := r.frame.df (r.section_sm r.ordV.sm hz) hx
  have c := r.frame.df (r.section_sm r.ordW.sm hz) hx
  have t := r.frame.df r.frame.sT hx
  have n := r.frame.df r.frame.sN hx
  have l := r.frame.df r.frame.sL hx
  have k := divergence_congr e
  have zr : divergence (r.b.second z) x = 0 :=
    r.hw.setting.divergence_varV _ _ (r.hw.within hx.1)
  rw [zr,divergence_add
    (X := fun y => r.tang z y • r.frame.T y + r.chi z y • r.frame.N y)
    (Y := fun y => r.eta z y • r.frame.L y) ((a.smul t).add (b.smul n)) (c.smul l),
    divergence_add (X := fun y => r.tang z y • r.frame.T y)
      (Y := fun y => r.chi z y • r.frame.N y) (a.smul t) (b.smul n),divergence_smul a t,divergence_smul b n,
    divergence_smul c l] at k
  have m : (r.speed x)⁻¹*r.d r.tang z x = fderiv ℝ (r.tang z) x (r.frame.T x) := by
    change (r.frame.speed x)⁻¹ * fderiv ℝ (r.tang z) x (r.frame.b.B x) = _
    rw [← r.frame.speed_smul hx,map_smul,smul_eq_mul,inv_mul_cancel_left₀ (r.frame.speed_ne hx)]
  change fderiv ℝ (r.chi z) x (r.frame.N x)+fderiv ℝ (r.eta z) x (r.frame.L x) =
    -1*((r.speed x)⁻¹*r.d r.tang z x + divergence r.frame.T x*r.tang z x +
        divergence r.frame.N x*r.chi z x+divergence r.frame.L x*r.eta z x)
  rw [m]
  linarith only [k]

theorem divV_order : r.Order 0 (r.x r.chi+r.y r.eta) :=
  r.sourceV_order.eq ((smAct r.frame.sN r.ordV.sm).add (smAct r.frame.sL r.ordW.sm))
    fun _ hz => (r.div_equationV _ hz).symm

end Run

end
end QS.CoreZero.Orbit
