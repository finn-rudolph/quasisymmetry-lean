module

public import QS.Proofs.CoreZeroPhysical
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

/-! Pass from ordered Cartesian derivatives to arbitrary smooth spatial directions and products. The
first argument remains a parameter. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


def cart (i : Fin 3) (f : Field) := dir (fun _ => ((0,EuclideanSpace.single i 1) : Pair)) f

def cartList : List (Fin 3) → Field → Field
  | [],f => f
  | i::l,f => cart i (cartList l f)

namespace Patch

variable (c : Patch) {f g : Field} {p : Pair}

theorem scart (h : c.Sm f) (i) : c.Sm (cart i f) :=
  c.basis.dir_smooth h contDiffOn_const

theorem scarts (h : c.Sm f) (l) : c.Sm (cartList l f) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact c.scart ih i

theorem frozen_carts (h : c.Sm f) (l : List (Fin 3)) (hp : p ∈ c.U) :
    cartList l f p = pds l (fun y => f (p.1,y)) p.2 := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih =>
    have e : (fun y => cartList l f (p.1,y)) =ᶠ[𝓝 p.2] pds l (fun y => f (p.1,y)) := by
      have a : ContinuousAt (fun y => (p.1,y)) p.2 := continuousAt_const.prodMk_nhds continuousAt_id
      filter_upwards [a.eventually (c.op.mem_nhds hp)] with y hy
      exact ih hy
    exact (frozen (c.df (c.scarts h l) hp) _).trans (DFunLike.congr_fun e.fderiv_eq _)

/-- Smooth multiples of arbitrary derivatives with fixed directions of a single scalar. -/
inductive Generated (u : Field) : Field → Prop
  | seed (l : List (Fin 3)) : Generated u (cartList l u)
  | sum {f g : Field} : Generated u f → Generated u g → Generated u (f+g)
  | mul {f g : Field} : c.Sm f → Generated u g → Generated u (f*g)
  | eq {f g : Field} : Generated u f → c.Sm g → EqOn f g c.U → Generated u g

namespace Generated

variable {c} {u : Field} {v : Spatial}

theorem smooth (h : c.Generated u f) (s : c.Sm u) : c.Sm f := by
  induction h with
  | seed l => exact c.scarts s l
  | sum _ _ a b => exact a.add b
  | mul a _ b => exact a.mul b
  | eq _ a _ _ => exact a

theorem diff (h : c.Generated u f) (s : c.Sm u) (a : c.Sm v) :
    c.Generated u (dir (lift v) f) := by
  have z := c.slift a
  induction h with
  | seed l =>
    have d (i : Fin 3) : c.Generated u ((fun p => v p i)*cart i (cartList l u)) :=
      .mul (c.scoord a i) (.seed (i::l))
    refine (((d 0).sum (d 1)).sum (d 2)).eq (c.basis.dir_smooth (c.scarts s l) z) ?_
    intro p hp
    have e := E3.eq_sum_single (v p)
    have t : lift v p = (v p 0) • ((0,EuclideanSpace.single 0 1):Pair) +
        (v p 1) • ((0,EuclideanSpace.single 1 1):Pair) +
        (v p 2) • ((0,EuclideanSpace.single 2 1):Pair) := by
      apply Prod.ext
      · simp [lift]
      · exact e
    simp only [Pi.mul_apply,Pi.add_apply,cart,dir,t,map_smul,map_add,smul_eq_mul]
  | sum l r a b =>
    exact (a.sum b).eq (c.basis.dir_smooth ((l.smooth s).add (r.smooth s)) z)
      fun _ hp => (c.basis.dir_add (l.smooth s) (r.smooth s) _ hp).symm
  | mul r l b =>
    exact ((Generated.mul (c.basis.dir_smooth r z) l).sum (.mul r b)).eq
      (c.basis.dir_smooth (r.mul (l.smooth s)) z)
        fun _ hp => (c.basis.dir_mul r (l.smooth s) _ hp).symm
  | eq _ a e h => exact h.eq (c.basis.dir_smooth a z) (c.basis.dir_eq e _)

theorem jet (h : c.Generated u f) (s : c.Sm u) (i j k) :
    c.Generated u (c.basis.jet f i j k) := by
  induction i with
  | succ i ih => exact ih.diff s c.sX
  | zero =>
    induction j with
    | succ j ih => exact ih.diff s c.sY
    | zero =>
      induction k with
      | succ k ih => exact ih.diff s c.sD
      | zero => exact h

theorem zero (h : c.Generated u f) (a : ∀ l, ∀ p ∈ corePairs c.b, cartList l u p = 0)
    (hp : p ∈ corePairs c.b) : f p = 0 := by
  induction h with
  | seed l => exact a l _ hp
  | sum _ _ a b => rw [Pi.add_apply,a,b,zero_add]
  | mul _ _ a => rw [Pi.mul_apply,a,mul_zero]
  | eq _ _ e h => exact (e (c.inc hp)).symm.trans h

theorem big {t : Track c.basis} {r : Signal} (h : c.Generated u f) (z : Near t c.b)
    (a : ∀ l, (cartList l u ∘ t.point) =O[sweep] r) :
    (f ∘ t.point) =O[sweep] r := by
  induction h with
  | seed l => exact a l
  | sum _ _ a b => exact a.add b
  | @mul f g sf _ a =>
    have b : (f ∘ t.point) =O[sweep] (1 : Signal) := z.raw_bound sf 0 0 0
    simpa only [Pi.one_apply,one_mul] using! b.mul a
  | eq _ _ e h =>
    apply h.congr' _ (EventuallyEq.refl _ _)
    filter_upwards [t.mem] with v hv
    exact e hv

end Generated
end Patch

end

end QS.CoreZero.Cylinder
