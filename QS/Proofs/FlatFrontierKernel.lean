module

public import QS.Proofs.FlatFrontierFullDerivative
public import QS.Proofs.FlatFrontierPrincipal
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Homogeneous transport with and without the slow column. The first derivative has the same
degree as the original constraint. Subsequent rows gain one degree apiece. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierOrbit FrontierStrip

abbrev MatU := Fin 6 → RowU
abbrev Z := ℂ × Plane

noncomputable section

def form : RowU →L[ℝ] Form :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => LinearMap.toContinuousLinearMap {
      toFun := fun v => a ⬝ᵥ v
      map_add' := dotProduct_add a
      map_smul' := fun c v => dotProduct_smul c a v }
    map_add' := by intro a b; ext v; exact add_dotProduct a b v
    map_smul' := by intro c a; ext v; exact smul_dotProduct c a v }

def op : MatU →L[ℝ] Op :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => ContinuousLinearMap.pi fun i => form (A i)
    map_add' := by intro A B; ext v i; exact add_dotProduct (A i) (B i) v
    map_smul' := by intro c A; ext v i; exact smul_dotProduct c (A i) v }

def composeRow {a b : ℕ} (u : Fin a → ℂ) (M : Fin a → Fin b → ℂ) : Fin b → ℂ :=
  fun i => u ⬝ᵥ (fun j => M j i)

theorem composeRow_apply {a b : ℕ} (u : Fin a → ℂ) (M : Fin a → Fin b → ℂ) (v : Fin b → ℂ) :
    composeRow u M ⬝ᵥ v = u ⬝ᵥ (fun j => M j ⬝ᵥ v) := by
  simp only [composeRow,dotProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

def meriv {P F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (d : FlatCollar)
    (a : P × Plane → F) (z : P × Plane) := d.chartT (fun y => a (z.1,y)) z.2

structure Kernel where
  A : Z → MatU
  b : Z → RowU
  p : Plane → ℂ
  C : Z → RowU
  cancel : Z → RowU
  H : Plane → ℂ

namespace Kernel

variable (R : Kernel) (d : FlatCollar)

/-- Unscaled slow column before the power of t is reinserted. -/
def column : ℕ → Plane → ℂ
  | 0 => R.H
  | i+1 => fun y => d.chartT (column i) y + R.p y * column i y

def weight (i : ℕ) (z : Z) := z.1 ^ (i-1) * R.column d i z.2

def row (full : Bool) : ℕ → Z → RowU
  | 0 => R.C
  | 1 => fun z => meriv d R.C z + R.cancel z + (if full then R.H z.2 • R.b z else 0)
  | i+2 => fun z =>
    let a := row full (i+1)
    composeRow (a z) (R.A z) + z.1 • (meriv d a z +
      (if full then R.weight d (i+1) z • R.b z else 0))

def matrix (full : Bool) (z : Z) : MatU := fun i => R.row d full i.val z

def bundle : Full where
  A z := (d.scaleT z.2 : ℂ) • op (R.A z)
  b z := (d.scaleT z.2 : ℂ) • form (R.b z)
  p z := (d.scaleT z.2 : ℂ) * R.p z.2
  L z := op (R.matrix d true z)
  H y i := if i.val < 2 then R.column d i.val y else 0
  rem z i := if i.val < 2 then 0 else z.1 ^ (i.val-2) * R.column d i.val z.2

theorem bundle_h (z : Z) (i : Fin 6) : (R.bundle d).h z i = R.weight d i.val z := by
  simp only [Full.h,bundle,Pi.add_apply,Pi.smul_apply,smul_eq_mul,weight]
  split
  · rename_i h
    rw [show i.val - 1 = 0 by omega,pow_zero,one_mul,mul_zero,add_zero]
  · rename_i h
    rw [show i.val - 1 = (i.val - 2)+1 by omega,pow_succ',zero_add,mul_assoc]

end Kernel

end

end QS.FrontierRows
