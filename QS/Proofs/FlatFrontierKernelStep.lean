module

public import QS.Proofs.FlatFrontierPDerivative
import Mathlib.Tactic.Ring

/-! Recover the exact transport recursion from the smooth extension
of the cancelled product C(t) A(t)/t. -/

@[expose] public section

namespace QS.FrontierRows

open FlatCollar FrontierOrbit FrontierStrip FlatFixed Set

def Cancellation (R : Kernel) (ε : ℝ) : Prop :=
  ∀ t ∈ disk, ∀ y : Plane, y.1 ∈ Icc 0 ε →
    composeRow (R.C (t,y)) (R.A (t,y)) = t • R.cancel (t,y)

noncomputable def factor (n : ℤ) (i : ℕ) := if i = 0 then (1:ℂ) else modeRoot n

theorem root_inv {n : ℤ} (hn : n ≠ 0) : modeRoot n * freq n = 1 :=
  mul_inv_cancel₀ (root_ne hn)

theorem inv_factor {n : ℤ} (hn : n ≠ 0) (i : ℕ) : factor n i ≠ 0 := by
  unfold factor
  split
  · exact one_ne_zero
  · exact root_ne hn

theorem deg_next {n : ℤ} (i : ℕ) :
    modeRoot n ^ max 5 (i+4) * factor n i = modeRoot n ^ max 5 (i+1+4) := by
  cases i with
  | zero => simp [factor]
  | succ i =>
    rw [factor,ite_eq_right (Nat.succ_ne_zero _),← pow_succ]
    congr 1

namespace Kernel

variable {d : FlatCollar} {R : Kernel} {n : ℤ} {ε : ℝ} {y : Plane}

theorem weight_eq (R : Kernel) (d : FlatCollar) (hn : n ≠ 0) (i : ℕ) (y : Plane) :
    d.chartT (fun z => R.weight d i (freq n,z)) y + R.p y * R.weight d i (freq n,y) =
      factor n i * R.weight d (i+1) (freq n,y) := by
  simp only [weight,T_const]
  cases i with
  | zero => simp [column,factor]
  | succ i =>
    have he : R.column d (i+1+1) y = d.chartT (R.column d (i+1)) y +
        R.p y * R.column d (i+1) y := by rw [column]
    rw [he,show i.succ+1-1 = i+1 by omega,pow_succ',factor,ite_eq_right (Nat.succ_ne_zero _),
      ← mul_assoc (modeRoot n),← mul_assoc (modeRoot n),root_inv hn]
    simp only [Nat.succ_sub_one]
    ring

theorem step (d : FlatCollar) (hc : Cancellation R ε) (hn : n ≠ 0) (hy : y.1 ∈ Icc 0 ε)
    (b : Bool) (i : ℕ) :
    let a := R.row d b i
    let z := (freq n,y)
    meriv d a z + modeRoot n • composeRow (a z) (R.A z) +
      (if b then R.weight d i z • R.b z else 0) =
      factor n i • R.row d b (i+1) z := by
  dsimp only
  cases i with
  | zero =>
    simp only [row,hc _ (freq_disk hn) y hy,smul_smul,root_inv hn,one_smul,factor,
      ↓reduceIte,weight,Nat.zero_sub,pow_zero,one_mul,column]
  | succ i =>
    conv => rhs; arg 2; rw [row]
    simp only [factor,ite_eq_right (Nat.succ_ne_zero _),smul_add,smul_smul,root_inv hn,one_smul]
    abel

end Kernel
end QS.FrontierRows
