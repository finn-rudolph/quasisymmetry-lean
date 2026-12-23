module

public import QS.Proofs.SliceDriftVector
public import QS.Proofs.SliceDriftIdeal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! `BinormalSliceRigidity`. The shear used here is a correction of the x derivative
by a longitude derivative. It leaves all base equations unchanged. The
velocity W is the physical velocity divided by the strength squared.
The coordinate vector B is the derivative with respect to t. -/

@[expose] public section

namespace QS.SliceDrift

open Matrix

variable {A R : Type*} [CommRing A] [CommRing R]

/-- Scalar and vector identities on the open disk. X = ∂x - λ D. -/
structure Surface (A : Type*) [CommRing A] where
  D : Diff A
  X : Diff A
  T : Diff A
  tx : ∀ a, T (D a) = D (T a)
  xd : ∀ a, X (D a) = D (X a)
  V : Vec A
  P : Vec A
  B : Vec A
  Λ : A
  lam : A
  TV : vd T V = vd D B
  XV : vd X V = vd D P
  XB : vd X B = vd T P + T lam • V
  x : A
  Xx : X x = 1
  Tx : T x = 0
  b : A
  u : A
  h : A
  Xb : X b = h
  Xu : X u = T b
  Dh : D h = 0
  Db : D b = 0
  Du : D u = 0
  a : A
  a₁ : A
  Xa : X a = a₁*b
  Ta : T a = a₁*u
  g : A
  normG : a*g = 1 - Λ*x*b + lam*(1-a)*u
  ρ : A
  I : A
  p : A
  DI : D I = 0
  TI : T I = 0
  Dp : D p = 0
  W : Vec A
  vel : W = g • V - u • P + b • B
  norm : (1+x)^2 * (W ⬝ᵥ W) = 1
  area : (1+x)^2 * (P ⬝ᵥ (B ⨯₃ V)) = 1
  covP : (1+x)^2 * (W ⬝ᵥ P) = lam*(1-a) + ρ*b
  covB : (1+x)^2 * (W ⬝ᵥ B) = x*Λ + ρ*u
  n : A
  wn : (B ⬝ᵥ B)*n = 1
  z : A
  DzDef : D (B ⬝ᵥ B) = 2*(B ⬝ᵥ B)*z
  half : A
  half_eq : 2*half = 1

namespace Surface

variable (k : Surface A)

def Q : Vec A := vd k.D k.V
def w : A := k.B ⬝ᵥ k.B
def τ : A := k.n * (k.B ⬝ᵥ vd k.D k.Q)
def y : A := k.τ - k.I
def s : A := k.n * (k.B ⬝ᵥ k.P)
def r : A := k.s^2 + k.n^2
def C : Vec A := vd k.X k.W

theorem inv : k.w*k.n = 1 := k.wn
theorem Dw : k.D k.w = 2*k.w*k.z := k.DzDef

include k in
theorem cancel_two (π : A →+* R) {u v : R} (h : 2*u = 2*v) : u = v := by
  have hh := congrArg π k.half_eq
  rw [map_mul,map_ofNat,map_one] at hh
  linear_combination π k.half * h + (v-u) * hh

theorem cancel_w (π : A →+* R) {u v : R} (h : π k.w*u = π k.w*v) : u = v := by
  have hh := congrArg π k.inv
  rw [map_mul,map_one] at hh
  linear_combination π k.n * h + (v-u) * hh

theorem dTQ : vd k.T k.Q = vd k.D (vd k.D k.B) := by
  rw [Q, vd_commute k.T k.V k.D k.tx, k.TV]

theorem dot_DQ : k.B ⬝ᵥ vd k.D k.Q = k.w*k.τ := by
  rw [τ,← mul_assoc,k.inv,one_mul]

theorem dot_P : k.B ⬝ᵥ k.P = k.s*k.w := by
  rw [s,mul_comm _ k.w,← mul_assoc,k.inv,one_mul]

theorem dot_DB : k.B ⬝ᵥ vd k.D k.B = k.w*k.z := by
  have h := k.DzDef
  rw [vd_dot, dotProduct_comm _ k.B] at h
  change _ = (k.B ⬝ᵥ k.B)*k.z
  rw [← two_mul, mul_assoc] at h
  exact k.cancel_two (RingHom.id A) h

theorem Dn : k.D k.n = -2*k.n*k.z := by
  rw [k.D.leibniz_of_mul_eq_one ((mul_comm _ _).trans k.inv), smul_eq_mul, k.Dw]
  linear_combination -2*k.n*k.z*k.inv

/-- Slice assumptions needed before differentiating in t. -/
structure Cut (π : A →+* R) : Prop where
  diff : ∀ {a b}, π a = π b → π (k.D a) = π (k.D b)
  x : π k.x = 0
  b : π k.b = 0
  u : π k.u = 0
  a : π k.a = 1
  force : π k.Λ - π (k.T k.lam) = 2*π k.I

/-- Slice assumptions available after differentiation in t. -/
structure First (π : A →+* R) : Prop extends k.Cut π where
  c : π (k.T k.b) = 0
  d : π (k.T k.u) = 0
  ρ : π k.ρ = 0
  slope : π k.a₁ = -2*π k.I - π k.p

end Surface

namespace Surface.Cut

variable {k : Surface A} {π : A →+* R} (h : k.Cut π)
include h

theorem g : π k.g = 1 := by
  have e := congrArg π k.normG
  simpa only [map_add,map_mul,map_sub,map_one,h.x,h.b,h.u,h.a,
    mul_zero,zero_mul,add_zero,sub_zero,one_mul] using e

theorem Xg : π (k.X k.g) = 0 := by
  have e := congrArg (fun z => π (k.X z)) k.normG
  simp only [map_add,map_sub,dmul,Derivation.map_one_eq_zero,k.Xa,k.Xu,k.Xb,k.Xx,
    map_mul,map_zero,map_one,h.x,h.b,h.u,h.a,mul_zero,zero_mul,add_zero,zero_add,sub_self,
    one_mul] at e
  exact e

theorem Tg : π (k.T k.g) = 0 := by
  have e := congrArg (fun z => π (k.T z)) k.normG
  simp only [map_add,map_sub,dmul,Derivation.map_one_eq_zero,k.Ta,k.Tx,
    map_mul,map_zero,map_one,h.x,h.b,h.u,h.a,mul_zero,zero_mul,add_zero,zero_add,sub_self,
    one_mul] at e
  exact e

theorem W : vm π k.W = vm π k.V := by
  rw [k.vel, vm_add,vm_sub,vm_smul,vm_smul,vm_smul,h.b,h.u,h.g,
    one_smul,zero_smul,zero_smul,sub_zero,add_zero]

theorem C : vm π k.C = vm π (vd k.D k.P) - π (k.T k.b) • vm π k.P + π k.h • vm π k.B := by
  rw [Surface.C,k.vel]
  simp only [vd_add, vd_sub, vd_smul, vm_add, vm_sub, vm_smul, k.XV, k.Xb, k.Xu,
    h.Xg,h.b,h.u,h.g,one_smul,zero_smul,add_zero,zero_add]

theorem TW : vm π (vd k.T k.W) = vm π (vd k.D k.B) - π (k.T k.u) • vm π k.P +
    π (k.T k.b) • vm π k.B := by
  rw [k.vel]
  simp only [vd_add, vd_sub, vd_smul, vm_add, vm_sub, vm_smul, k.TV,
    h.Tg,h.b,h.u,h.g,one_smul,zero_smul,add_zero,zero_add]

theorem vv : vm π k.V ⬝ᵥ vm π k.V = 1 := by
  simpa only [map_mul,map_pow,map_add,map_one,h.x,add_zero,one_pow,one_mul,vm_dot,h.W]
    using congrArg π k.norm

theorem vp : vm π k.V ⬝ᵥ vm π k.P = 0 := by
  simpa only [map_mul,map_pow,map_add,map_one,map_sub,h.x,h.a,h.b,
    sub_self,mul_zero,add_zero,one_pow,one_mul,vm_dot,h.W] using congrArg π k.covP

theorem vb : vm π k.V ⬝ᵥ vm π k.B = 0 := by
  simpa only [map_mul,map_pow,map_add,map_one,h.x,h.u,
    mul_zero,zero_mul,add_zero,one_pow,one_mul,vm_dot,h.W] using congrArg π k.covB

theorem det : vm π k.P ⬝ᵥ (vm π k.B ⨯₃ vm π k.V) = 1 := by
  simpa only [map_mul,map_pow,map_add,map_one,h.x,add_zero,one_pow,one_mul,vm_dot,vm_cross]
    using congrArg π k.area

theorem vc : vm π k.V ⬝ᵥ vm π k.C = -1 := by
  have e := congrArg (fun z => π (k.X z)) k.norm
  simp only [dmul,dsq,map_add,Derivation.map_one_eq_zero,vd_dot,k.Xx,
    map_mul,map_add,map_zero,map_pow,map_one,map_ofNat,h.x,vm_dot,h.W,h.vv] at e
  rw [dotProduct_comm _ (vm π k.V)] at e
  apply k.cancel_two π
  unfold Surface.C
  linear_combination e

theorem vdp : vm π k.V ⬝ᵥ vm π (vd k.D k.P) = -1 := by
  have e := h.vc
  rw [h.C, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    h.vp,h.vb,smul_zero,smul_zero,sub_zero,add_zero] at e
  exact e

theorem pair {U : Vec A} (hu : vm π k.V ⬝ᵥ vm π U = 0) :
    vm π k.Q ⬝ᵥ vm π U + vm π k.V ⬝ᵥ vm π (vd k.D U) = 0 := by
  have e := h.diff (a := k.V ⬝ᵥ U) (b := 0) (by rw [vm_dot,hu,map_zero])
  rw [vd_dot,map_add,vm_dot,vm_dot,map_zero,map_zero] at e
  exact e

theorem qp : vm π k.Q ⬝ᵥ vm π k.P = 1 := by
  have e := h.pair h.vp
  rw [h.vdp] at e
  linear_combination e

theorem vq : vm π k.V ⬝ᵥ vm π k.Q = 0 := by
  have e := h.diff (a := k.V ⬝ᵥ k.V) (b := 1) (by rw [vm_dot,h.vv,map_one])
  rw [vd_dot,dotProduct_comm _ k.V,map_add,vm_dot,Derivation.map_one_eq_zero,map_zero] at e
  apply k.cancel_two π
  unfold Surface.Q
  linear_combination e

theorem vdb : vm π k.V ⬝ᵥ vm π (vd k.D k.B) = 0 := by
  have e := congrArg (fun z => π (k.T z)) k.norm
  simp only [dmul,dsq,map_add,Derivation.map_one_eq_zero,vd_dot,k.Tx,
    map_mul,map_zero,map_pow,map_one,map_ofNat,h.x,vm_dot,h.W,h.vv,h.TW] at e
  rw [dotProduct_comm _ (vm π k.V)] at e
  simp only [dotProduct_add,dotProduct_sub,dotProduct_smul,h.vp,h.vb,smul_zero] at e
  apply k.cancel_two π
  linear_combination e

theorem qb : vm π k.Q ⬝ᵥ vm π k.B = 0 := by
  have e := h.pair h.vb
  rw [h.vdb,add_zero] at e
  exact e

theorem frame : Frame (vm π k.V) (vm π k.Q) (vm π k.B) (π k.w) (π k.n) := by
  refine ⟨h.vv,(dotProduct_comm _ _).trans h.vb, (vm_dot _ _ _).symm, ?_, ?_⟩
  · rw [← map_mul,k.inv,map_one]
  · exact cross_of_area _ _ _ _ h.vq ((dotProduct_comm _ _).trans h.qb)
      ((dotProduct_comm _ _).trans h.qp) h.det

end Surface.Cut

end QS.SliceDrift
