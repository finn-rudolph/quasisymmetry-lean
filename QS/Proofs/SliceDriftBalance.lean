module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! `BinormalSliceRigidity`. A local balance law for the residuals of the two wave
equations. With weight w the first and second derivatives of the residuals
cancel after subtracting a single flux derivative. This avoids comparison
with a second curve. -/

@[expose] public section

namespace QS.SliceDrift

variable {A : Type*} [CommRing A]

abbrev Diff (A : Type*) [CommRing A] := Derivation ℤ A A

theorem dmul (D : Diff A) (a b : A) : D (a*b) = D a * b + a * D b := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem dsq (D : Diff A) (a : A) : D (a^2) = 2 * a * D a := by
  rw [sq, dmul]; ring

theorem dnum (D : Diff A) (n : ℕ) [n.AtLeastTwo] : D (ofNat(n) : A) = 0 :=
  D.map_natCast n

/-- Material and spatial derivatives, and the scalar invariants.
Here M already includes the constant shift A = v + 2I. -/
structure Wave (A : Type*) [CommRing A] where
  D : Diff A
  M : Diff A
  commute : ∀ a, M (D a) = D (M a)
  w : A
  z : A
  y : A
  v : A
  q : A
  Dv : D v = 0
  Mv : M v = 0
  Dq : D q = 0
  Mq : M q = 0
  Dw : D w = 2*w*z

namespace Wave

variable (u : Wave A)

def R : A := u.D u.z + (u.v - 2*u.y)*u.y + u.q*u.w

def S : A := u.D u.y - (u.v - 2*u.y)*u.z

def e : A := u.w * (u.R^2 + u.S^2)

def flux : A := u.w * (-2*u.R*u.D u.S + 2*u.S*u.D u.R +
  (u.v - 4*u.y)*u.R^2 + u.v*u.S^2 + 4*u.z*u.R*u.S)

def U : A := u.M u.R + u.D (u.D u.S) - (u.v - 4*u.y)*u.D u.R

def V : A := u.M u.S - u.D (u.D u.R) - 4*u.z*u.D u.R - u.v*u.D u.S

def errZ : A := u.M u.z + u.D u.S

def errY : A := u.M u.y - u.D u.R - (2*u.z*u.R + 2*u.y*u.S)

theorem U_eq : u.U = u.D u.errZ +
    (u.v - 4*u.y)*(u.errY + (2*u.z*u.R + 2*u.y*u.S)) + u.q*u.M u.w := by
  unfold U errZ errY
  have hm : u.M u.R = u.D (u.M u.z) + (u.v - 4*u.y)*u.M u.y + u.q*u.M u.w := by
    unfold R
    simp only [map_add, dmul, map_sub, dnum, u.Mv, u.Mq, u.commute]
    ring
  rw [hm, map_add]
  ring

theorem V_eq : u.V = u.D u.errY + 2*u.D u.z*u.R + 2*u.D u.y*u.S +
    2*u.z*(u.errY + (2*u.z*u.R + 2*u.y*u.S)) - (u.v - 2*u.y)*u.errZ := by
  have hm : u.M u.S = u.D (u.M u.y) - (u.v - 2*u.y)*u.M u.z + 2*u.z*u.M u.y := by
    unfold S
    simp only [map_sub, dmul, dnum, u.Mv, u.commute]
    ring
  unfold V errY errZ
  rw [hm]
  simp only [map_sub, map_add, dmul, dnum]
  ring

/-- The flux absorbs all D derivatives of R and S. -/
theorem balance : u.M u.e - u.D u.flux =
    2*u.w * (u.R*u.U + u.S*u.V) +
    u.M u.w * (u.R^2 + u.S^2) +
    u.w * (4*u.D u.y*u.R^2 - 4*u.D u.z*(u.R*u.S) -
      2*u.z*((u.v - 4*u.y)*u.R^2 + u.v*u.S^2 + 4*u.z*(u.R*u.S))) := by
  unfold e flux U V
  simp only [map_add, map_sub, map_neg, dmul, dsq, dnum, u.Dv, u.Dw]
  ring

theorem balance_mem {I J : Ideal A} (hIJ : I ≤ J)
    (hD : ∀ a ∈ I, u.D a ∈ I)
    (hZ : u.errZ ∈ I) (hY : u.errY ∈ I) (hW : u.M u.w ∈ J)
    (hR : u.R ∈ J) (hS : u.S ∈ J) :
    u.M u.e - u.D u.flux ∈ J * J := by
  have hE := J.add_mem (hIJ hY) (J.add_mem (J.mul_mem_left (2*u.z) hR) (J.mul_mem_left (2*u.y) hS))
  have hU : u.U ∈ J := by
    rw [U_eq]
    exact J.add_mem (J.add_mem (hIJ (hD _ hZ)) (J.mul_mem_left _ hE)) (J.mul_mem_left _ hW)
  have hV : u.V ∈ J := by
    rw [V_eq]
    exact J.sub_mem (J.add_mem (J.add_mem (J.add_mem (hIJ (hD _ hY)) (J.mul_mem_left _ hR))
      (J.mul_mem_left _ hS)) (J.mul_mem_left _ hE)) (J.mul_mem_left _ (hIJ hZ))
  have hRR : u.R^2 ∈ J * J := by rw [sq]; exact Ideal.mul_mem_mul hR hR
  have hSS : u.S^2 ∈ J * J := by rw [sq]; exact Ideal.mul_mem_mul hS hS
  have hRS := Ideal.mul_mem_mul hR hS
  rw [balance]
  repeat' first | assumption | apply add_mem | apply sub_mem | exact Ideal.mul_mem_mul hR hU |
    exact Ideal.mul_mem_mul hS hV | apply Ideal.mul_mem_left

end Wave

end QS.SliceDrift
