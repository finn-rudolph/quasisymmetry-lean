module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import QS.Proofs.CoreZeroStair
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Evaluate normalized identities additively, including higher slots that cancel before any bounds
are imposed. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section


def pool : Submodule ℝ Signal where
  carrier := {f | Bound f}
  zero_mem' := isBigO_zero _ _
  add_mem' := fun h k => IsBigO.add h k
  smul_mem' := by
    intro a f hf
    exact (show f =O[sweep] (1 : Signal) from hf).const_mul_left a

def toSignals : pool →+ signals where
  toFun f := ⟨f.val, f.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def project : Signal →ₗ[ℝ] pool :=
  (pool.subtype.exists_leftInverse_of_injective pool.ker_subtype).choose

def shadow : Signal →+ Q := cl.toAddMonoidHom.comp (toSignals.comp project.toAddMonoidHom)

variable {f g : Signal}

theorem Bound.shadow_eq (h : Bound f) : shadow f = cl ⟨f,h⟩ := by
  have e : project.comp pool.subtype = LinearMap.id :=
    (pool.subtype.exists_leftInverse_of_injective pool.ker_subtype).choose_spec
  have r : project f = ⟨f,h⟩ := DFunLike.congr_fun e (⟨f,h⟩ : pool)
  change cl (toSignals (project f)) = _
  rw [r]
  rfl

theorem Bound.zero_iff (h : Bound f) : shadow f = 0 ↔ Small f := by
  rw [h.shadow_eq,cl_zero]

theorem Small.bound (h : Small f) : Bound f := ((isLittleO_one_iff ℝ).mpr h).isBigO

theorem Small.shadow_zero (h : Small f) : shadow f = 0 := h.bound.zero_iff.mpr h

theorem shadow_congr (h : f =ᶠ[sweep] g) : shadow f = shadow g := by
  rw [← sub_eq_zero,← map_sub]
  apply Small.shadow_zero
  exact tendsto_const_nhds.congr' (h.mono fun _ he => (sub_eq_zero.mpr he).symm)

theorem shadow_mul (h : Bound f) (k : Bound g) :
    shadow (f*g) = shadow f * shadow g := by
  rw [(h.mul k).shadow_eq,h.shadow_eq,k.shadow_eq,← map_mul]
  rfl

theorem shadow_diff (h : Bound f) (k : Bound g)
    (d : ∀ᶠ n in atTop, f (n,period) = f (n,0) ∧
      ∀ t ∈ times, HasDerivAt (fun u => f (n,u)) (g (n,t)) t) :
    Diff (shadow f) (shadow g) :=
  ⟨⟨f,h⟩,⟨g,k⟩,h.shadow_eq.symm,k.shadow_eq.symm,d⟩

def half : Q := shadow (fun _ => 1/2)

theorem half_diff : Diff half 0 := by
  rw [← map_zero shadow]
  have e : Bound (fun _ => 1/2) := isBigO_const_const _ (by norm_num : (1:ℝ) ≠ 0) _
  exact shadow_diff e (isBigO_zero _ _) (Eventually.of_forall fun n =>
    ⟨rfl,fun _ _ => hasDerivAt_const _ _⟩)

theorem half_two : half * 2 = 1 := by
  rw [mul_two,half,← map_add]
  have h : (fun _ : Index => (1:ℝ)/2) + (fun _ => 1/2) = 1 := by ext; simp; norm_num
  rw [h,(show Bound 1 from isBigO_refl _ _).shadow_eq]
  exact map_one cl

theorem cancel_two {a b : Q} (h : 2*a=2*b) : a=b := by
  simpa only [← mul_assoc,half_two,one_mul] using congrArg (half * ·) h

end

end QS.CoreZero.Cylinder
