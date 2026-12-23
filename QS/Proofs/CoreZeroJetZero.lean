module

public import QS.Proofs.CoreZeroGenerated
public import QS.Proofs.CoreZeroFree
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Vanishing to all orders of the normalized velocity components before rescaling. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background

namespace Patch

variable (c : Patch)

def Fades (f : Field) : Prop := c.Sm f ∧ ZeroJets c.basis c.b f

namespace Fades

variable {c} {f g : Field}

theorem sum (u : c.Fades f) (v : c.Fades g) : c.Fades (f+g) := by
  refine ⟨u.1.add v.1,fun i j k p hp => ?_⟩
  rw [c.basis.jet_add u.1 v.1 _ _ _ (c.inc hp),u.2 i j k p hp,v.2 i j k p hp,add_zero]

theorem eq (u : c.Fades f) (s : c.Sm g) (e : EqOn f g c.U) : c.Fades g :=
  ⟨s,fun i j k p hp => (c.basis.jet_eq e i j k (c.inc hp)).symm.trans (u.2 i j k p hp)⟩

end Fades

variable {f g : Field}

theorem fades_of_gen (s : c.Sm f) (u : c.Generated f g)
    (e : ∀ l, ∀ p ∈ corePairs c.b, cartList l f p = 0) : c.Fades g :=
  ⟨u.smooth s,fun i j k _ hp => (u.jet s i j k).zero e hp⟩

theorem flat_coord (r : Fin 3) (l : List (Fin 3)) (p : Pair) (hp : p ∈ corePairs c.b) :
    cartList l (fun p => delta c.b p r) p = 0 := by
  rw [c.frozen_carts (c.scoord c.sdelta r) l (c.inc hp)]
  let f := c.b.K - fit c.b.K p.1
  have s : ContDiffOn ℝ ∞ f c.b.U :=
    c.b.core.extended.action.generator_smooth.sub (contDiff_rot _ _).contDiffOn
  have a := partial_iterated c.b.fill.equilibrium.isOpen s l.get r (c.b.fill.axis.1 hp.2)
  have z : iteratedFDeriv ℝ l.length f p.2 = 0 := by
    unfold f
    rw [fit,(c.hw.exact_fit p.1 hp.1).1,(c.hw.exact_fit p.1 hp.1).2]
    exact c.b.flat p.2 hp.2 _
  rw [List.ofFn_get,z] at a
  change pds l (comp f r) p.2 = 0
  simpa using a

theorem flat_component {v : Spatial} (s : c.Sm v) : c.Fades (c.component v) := by
  have e (r : Fin 3) :
      c.Fades (((fun p => v p r) / c.N) * (fun p => delta c.b p r)) :=
    c.fades_of_gen (c.scoord c.sdelta r)
      (.mul ((c.scoord s r).div c.sN fun _ h => c.nn h) (.seed [])) (c.flat_coord r)
  refine (((e 0).sum (e 1)).sum (e 2)).eq (c.scomp s) ?_
  intro p _
  simp only [component,dot,Pi.add_apply,Pi.div_apply,Pi.mul_apply,inner_eq_coords]
  ring

theorem flat : c.chart.Flat :=
  ⟨(c.flat_component c.sX).2,(c.flat_component c.sY).2,(c.flat_component c.sD).2⟩

end Patch

end

end QS.CoreZero.Cylinder
