module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A small algebra for the H1 normal test. Keep two linear inputs
Y and dY and their three products. The remaining inputs annihilate
the entire normal ideal. All coefficients are rational. -/

@[expose] public section

namespace QS.AngularHOne

structure Jet where
  k : ℚ
  e : Fin 8 → ℚ
  y : ℚ
  t : ℚ
  yy : ℚ
  yt : ℚ
  tt : ℚ

namespace Jet

def c (r : ℚ) : Jet := ⟨r,fun _ => 0,0,0,0,0,0⟩
def eps (i : Fin 8) : Jet := { c 0 with e := fun j => if i = j then 1 else 0 }
def Y : Jet := { c 0 with y := 1 }
def T : Jet := { c 0 with t := 1 }
def add (a b : Jet) : Jet :=
  ⟨a.k+b.k,fun i => a.e i+b.e i,a.y+b.y,a.t+b.t,a.yy+b.yy,a.yt+b.yt,a.tt+b.tt⟩
def sc (r : ℚ) (a : Jet) : Jet :=
  ⟨r*a.k,fun i => r*a.e i,r*a.y,r*a.t,r*a.yy,r*a.yt,r*a.tt⟩
def mul (a b : Jet) : Jet :=
  ⟨a.k*b.k,fun i => a.k*b.e i+b.k*a.e i,a.k*b.y+b.k*a.y,a.k*b.t+b.k*a.t,
    a.k*b.yy+b.k*a.yy+a.y*b.y, a.k*b.yt+b.k*a.yt+a.y*b.t+a.t*b.y,
    a.k*b.tt+b.k*a.tt+a.t*b.t⟩

/-- The two inputs need only vanish together in degree three. -/
structure Env (A : Type) [CommRing A] where
  e : Fin 8 → A
  y : A
  t : A
  ee : ∀ i j, e i * e j = 0
  ey : ∀ i, e i * y = 0
  et : ∀ i, e i * t = 0
  yyy : y * y * y = 0
  yyt : y * y * t = 0
  ytt : y * t * t = 0
  ttt : t * t * t = 0

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] (u : Env A)

def scalar : ℚ →+* A := (algebraMap ℂ A).comp (Rat.castHom ℂ)
def lin (a : Jet) := ∑ i, scalar (a.e i)*u.e i
def val (a : Jet) :=
  scalar a.k + lin u a + scalar a.y*u.y + scalar a.t*u.t +
    scalar a.yy*(u.y*u.y) + scalar a.yt*(u.y*u.t) + scalar a.tt*(u.t*u.t)

theorem val_c (r : ℚ) : val u (c r) = scalar r := by simp [val,c,lin]
theorem val_eps (i : Fin 8) : val u (eps i) = u.e i := by
  simp [val,eps,c,lin,apply_ite]
theorem val_Y : val u Y = u.y := by simp [val,Y,c,lin]
theorem val_T : val u T = u.t := by simp [val,T,c,lin]
theorem val_add (a b : Jet) : val u (add a b) = val u a + val u b := by
  simp only [val,add,lin,map_add,add_mul,Finset.sum_add_distrib]
  ring
theorem val_sc (r : ℚ) (a : Jet) : val u (sc r a) = scalar r*val u a := by
  have h : lin u (sc r a) = scalar r*lin u a := by
    simp only [lin,sc,map_mul,Finset.mul_sum,mul_assoc]
  unfold val
  rw [h]
  simp only [sc,map_mul]
  ring

private theorem lin_zero (a : Jet) {z : A} (hz : ∀ i, u.e i * z = 0) : lin u a * z = 0 := by
  simp [lin,Finset.sum_mul,mul_assoc,hz]

private theorem lin_mul (a b : Jet) :
    lin u (mul a b) = scalar a.k * lin u b + scalar b.k * lin u a := by
  simp only [lin,mul,map_add,map_mul,Finset.mul_sum,mul_assoc,add_mul,Finset.sum_add_distrib]

private theorem ann (a b : Jet) : lin u a * lin u b = 0 := by
  apply lin_zero
  intro i
  rw [mul_comm]
  exact lin_zero _ _ (fun j => u.ee j i)

def high (a : Jet) := lin u a + scalar a.yy*(u.y*u.y) + scalar a.yt*(u.y*u.t) +
    scalar a.tt*(u.t*u.t)

private theorem high_y (a : Jet) : high u a * u.y = 0 := by
  unfold high
  linear_combination lin_zero u a u.ey + scalar a.yy*u.yyy + scalar a.yt*u.yyt +
    scalar a.tt*u.ytt

private theorem high_t (a : Jet) : high u a * u.t = 0 := by
  unfold high
  linear_combination lin_zero u a u.et + scalar a.yy*u.yyt + scalar a.yt*u.ytt +
    scalar a.tt*u.ttt

private theorem high_high (a b : Jet) : high u a * high u b = 0 := by
  have he : high u a * lin u b = 0 := by
    unfold high
    linear_combination ann u a b + (scalar a.yy*u.y+scalar a.yt*u.t)*lin_zero u b u.ey +
      scalar a.tt*u.t*lin_zero u b u.et
  unfold high at *
  have h₁ := high_y u a
  have h₂ := high_t u a
  unfold high at h₁ h₂
  linear_combination he + (scalar b.yy*u.y+scalar b.yt*u.t)*h₁ +
    scalar b.tt*u.t*h₂

-- Reduce the degree-four product by first pairing off the high-order summands.
set_option maxHeartbeats 600000 in
theorem val_mul (a b : Jet) : val u (mul a b) = val u a * val u b := by
  have h₁ := high_y u a
  have h₂ := high_t u a
  have h₃ := high_y u b
  have h₄ := high_t u b
  have h₅ := high_high u a b
  unfold high at *
  unfold val
  rw [lin_mul]
  simp only [mul,map_mul,map_add]
  linear_combination -h₅ - scalar b.y*h₁ - scalar b.t*h₂ - scalar a.y*h₃ - scalar a.t*h₄

end
end Jet
end QS.AngularHOne
