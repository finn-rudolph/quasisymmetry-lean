module

public import QS.Proofs.CoreZeroGainComponents
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Lift scalar derivative bounds to the jet seminorm used in `ZeroHessianRotation`. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {a : Sig} {j : ℕ}

theorem Jet.componentU (u : r.Jet a j r.phi) (z : r.Jet a j r.psi) (i) :
    r.Jet a j (r.vec (.inl i)) := by
  have m := (u.mul (r.fixed_sm r.sCinv)).mul (r.sm_coord (r.fixed_sm r.frame.sN) i)
  have n := z.mul (r.sm_coord (r.fixed_sm r.frame.sL) i)
  refine (m.add n).eq (r.smVec _) ?_
  intro b _ x hx
  change r.N x i*((r.c x)⁻¹*r.phi b x) + r.L x i*r.psi b x = r.b.departure b x i
  conv_rhs => rw [r.expandU b hx]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem Jet.componentV (u : r.Jet a j r.phi) (z : r.Jet a j r.psi)
    (v : r.Jet a j r.chi) (w : r.Jet a j r.eta) (i) :
    r.Jet a j (r.vec (.inr i)) := by
  have t : r.Jet a j r.tang := (u.mul (r.fixed_sm r.sP₁)).add (z.mul (r.fixed_sm r.sP₂))
  have d := t.mul (r.sm_coord (r.fixed_sm r.frame.sT) i)
  have m := v.mul (r.sm_coord (r.fixed_sm r.frame.sN) i)
  have n := w.mul (r.sm_coord (r.fixed_sm r.frame.sL) i)
  refine ((d.add m).add n).eq (r.smVec _) ?_
  intro b _ x hx
  change r.frame.T x i*r.tang b x + r.N x i*r.chi b x + r.L x i*r.eta b x =
    r.b.second b x i
  conv_rhs => rw [r.expandV b hx]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem Jet.assemble (u : r.Jet a j r.phi) (z : r.Jet a j r.psi)
    (v : r.Jet a j r.chi) (w : r.Jet a j r.eta) : r.J j =O[sweep] a := by
  apply r.jets_all
  rintro (i|i)
  · exact u.componentU z i
  · exact u.componentV z v w i

end Run

end
end QS.CoreZero.Orbit
