module

public import QS.Proofs.SliceDriftArea
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The second normal equation. This is the only step using the central
pressure identity or the bound on the fluctuation itself. -/

@[expose] public section

namespace QS.SliceDrift.Surface

open Matrix

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
  {k : Surface A} {π : A →+* R} {σ : A →+* S}

namespace First

variable (j : k.First π)
include j

theorem XXg : π (k.X (k.X k.g)) = (2*π k.I + π k.p - 2*π k.Λ)*π k.h := by
  have h := j.toCut
  have e := congrArg (fun a => π (k.X (k.X a))) k.normG
  simp only [map_add,map_sub,dmul,k.Xa,k.Xb,k.Xu,k.Xx,Derivation.map_one_eq_zero,
    map_mul,map_zero,map_one,h.x,h.b,h.u,h.a,h.g,h.Xg,j.c,j.slope,
    mul_zero,zero_mul,one_mul,mul_one,add_zero,zero_add,sub_self] at e
  linear_combination e

theorem vxp : π (k.V ⬝ᵥ vd k.X k.P) = π (-cp k) := by
  have h := j.toCut
  have e := congrArg (fun a => π (k.X a)) k.covP
  simp only [map_add,map_sub,dmul,dsq,vd_dot,k.Xa,k.Xb,k.Xx,Derivation.map_one_eq_zero,
    map_mul,map_zero,map_one,map_pow,map_ofNat,h.x,h.b,h.a,j.ρ,vm_dot,h.W,h.vp] at e
  rw [map_neg,← j.cp_eq,vm_dot,vm_dot, Surface.C]
  linear_combination e

theorem vxc : vm π k.V ⬝ᵥ vm π (vd k.X k.C) = 3 - vm π k.C ⬝ᵥ vm π k.C := by
  have h := j.toCut
  have e := congrArg (fun a => π (k.X (k.X a))) k.norm
  simp only [map_add,dmul,dsq,vd_dot,k.Xx,Derivation.map_one_eq_zero,dnum,
    map_mul,map_zero,map_one,map_pow,map_ofNat,h.x,vm_dot,h.W,h.vv] at e
  have hc := h.vc
  unfold Surface.C at hc ⊢
  rw [dotProduct_comm (vm π (vd k.X k.W)) (vm π k.V),
    dotProduct_comm (vm π (vd k.X (vd k.X k.W))) (vm π k.V),hc] at e
  apply k.cancel_two π
  linear_combination e

theorem vdxp : vm π k.V ⬝ᵥ vm π (vd k.D (vd k.X k.P)) =
    -π (k.D (cp k)) - vm π k.Q ⬝ᵥ vm π (vd k.X k.P) := by
  have e := j.toCut.diff j.vxp
  rw [vd_dot,map_add,vm_dot,vm_dot,map_neg,map_neg] at e
  unfold Q
  linear_combination e

end First

namespace Motion

variable (m : k.Motion π σ)
include m

theorem XC : vm π (vd k.X k.C) =
    π (k.X (k.X k.g)) • vm π k.V + vm π (vd k.D (vd k.X k.P)) -
    π (k.X (k.T k.b)) • vm π k.P + π (k.X k.h) • vm π k.B +
    (2*π k.h) • (vm π (vd k.T k.P) + π (k.T k.lam) • vm π k.V) := by
  have h := m.now.toCut
  unfold C
  rw [k.vel]
  simp only [vd_add,vd_sub,vd_smul,k.XV,k.XB,k.Xu,k.Xb,vd_commute k.X k.P k.D k.xd,
    vm_add,vm_sub,vm_smul,h.Xg,h.g,h.b,h.u,m.now.c,one_smul,zero_smul,add_zero,zero_add]
  rw [mul_smul, two_smul]
  abel

theorem qxp : vm π k.Q ⬝ᵥ vm π (vd k.X k.P) =
    (vm π k.C ⬝ᵥ vm π k.C) - 3 - π (k.D (First.cp k)) + π k.h*(π k.p-2*π k.I) -
      2*π k.h*(-π k.τ + π k.s*π k.w*π k.z) := by
  have h := m.now.toCut
  have e := m.now.vxc
  rw [m.XC] at e
  simp only [dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    m.vtp,m.now.vdxp,m.now.XXg,h.vv,h.vp,h.vb] at e
  linear_combination -e - 2*π k.h*h.force

theorem Ts : π (k.T k.s) = π (1 - k.h*k.p + k.n*(4*k.y*k.τ - 2*k.D k.z)) := by
  rw [m.Ts_area,m.qxp,m.now.cc]
  simp only [First.cp,map_add,map_sub,map_neg,dmul,dsq,dnum,k.Dn,k.Dw,map_zero,
    map_one,map_mul,map_ofNat,map_pow,m.now.Ds,speed,phase,y,k.DI]
  linear_combination -4*π k.s*π k.z*(π k.τ - π k.I)*m.now.toCut.wn

end Motion

end QS.SliceDrift.Surface
