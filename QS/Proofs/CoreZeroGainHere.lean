module

public import QS.Proofs.CoreZeroGainComponents
import QS.Proofs.AngularDefectCurrent
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Background coefficients at the moving phase and at the fit.
Nonvanishing smooth coefficients are invertible uniformly. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

theorem cancel_cost {a b c : Sig} (p : c =Θ[sweep] (1:Sig))
    (h : (c*a) =O[sweep] b) : a =O[sweep] b := by
  have k := prod p.2 (isBigO_refl a sweep)
  rw [one_mul] at k
  exact k.trans h

theorem remove_cost {a b c : Sig} (p : a =O[sweep] c)
    (h : (a+b) =O[sweep] c) : b =O[sweep] c := by
  have k : (a+b-a) =O[sweep] c := h.sub p
  rwa [add_sub_cancel_left] at k

namespace Run

variable (r : Run)

def here (f : RF) := r.val (fixed f)
def start (f : RF) := seq (f ∘ r.z)

theorem here_bound {f : RF} (s : r.frame.Smooth f) : r.here f =O[sweep] (1:Sig) :=
  r.bounded (r.fixed_sm s)

theorem start_bound {f : RF} (s : r.frame.Smooth f) : r.start f =O[sweep] (1:Sig) :=
  r.bounded (f := fun z _ => f z)
    (s.comp contDiffOn_fst (fun _ hp => hp.1))

theorem here_unit {f : RF} (s : r.frame.Smooth f) (k : ∀ x ∈ r.frame.patch, f x ≠ 0) :
    r.here f =Θ[sweep] (1:Sig) := by
  have a := times' (isBigO_refl (r.here f) sweep) (r.here_bound (s.inv k))
  refine ⟨r.here_bound s,a.congr' ?_ (EventuallyEq.refl _ _)⟩
  filter_upwards [r.location] with x hx
  exact mul_inv_cancel₀ (k _ hx.2)

theorem start_unit {f : RF} (s : r.frame.Smooth f) (k : ∀ x ∈ r.frame.patch, f x ≠ 0) :
    r.start f =Θ[sweep] (1:Sig) := by
  have a := times' (isBigO_refl (r.start f) sweep) (r.start_bound (s.inv k))
  refine ⟨r.start_bound s,a.congr' ?_ (EventuallyEq.refl _ _)⟩
  filter_upwards [r.location] with x hx
  exact mul_inv_cancel₀ (k _ hx.1)

theorem force_unit : r.here r.c =Θ[sweep] (1:Sig) :=
  r.here_unit r.sC (fun _ hx => r.frame.force_ne hx)

theorem sQ : r.frame.Smooth r.q :=
  r.frame.sA.div r.sSq fun _ hx => (r.b.fill.equilibrium.strengthSq_pos (r.frame.sub hx)).ne'

theorem q_ne {x} (hx : x ∈ r.frame.patch) : r.q x ≠ 0 :=
  div_ne_zero (r.frame.A_ne hx) (r.b.fill.equilibrium.strengthSq_pos (r.frame.sub hx)).ne'

theorem q_unit : r.Q =Θ[sweep] (1:Sig) := r.start_unit r.sQ (fun _ hx => r.q_ne hx)

theorem raw_R (j) : r.raw j =O[sweep] r.R j := by
  apply cancel_cost r.q_unit
  rw [← r.traceW]
  exact r.W_R _

end Run

end
end QS.CoreZero.Orbit
