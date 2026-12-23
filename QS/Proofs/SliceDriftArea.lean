module

public import QS.Proofs.SliceDriftMotion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The area derivative supplies the missing transverse component of TP.
The remaining contraction Q·XP is fixed by the second norm derivative. -/

@[expose] public section

namespace QS.SliceDrift.Surface

open Matrix

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
  {k : Surface A} {π : A →+* R} {σ : A →+* S}

namespace Cut

variable (h : k.Cut π)
include h

theorem dotP (Z : Vec R) : Z ⬝ᵥ vm π k.P =
    π k.n*(vm π k.Q ⬝ᵥ Z) + π k.s*(vm π k.B ⬝ᵥ Z) := by
  rw [h.frame.split Z _,h.vp,h.qp,Cut.bp]
  linear_combination π k.s*(vm π k.B ⬝ᵥ Z)*h.wn

theorem area_deriv :
    vm π k.Q ⬝ᵥ vm π (vd k.X k.P) + π k.n*(vm π k.B ⬝ᵥ vm π (vd k.T k.P)) -
      π k.s*(vm π k.Q ⬝ᵥ vm π (vd k.T k.P)) = -1 := by
  have e := congrArg (fun a => π (k.X a)) k.area
  simp only [dmul,dsq,map_add,k.Xx,Derivation.map_one_eq_zero,vd_dot,vd_cross,k.XV,
    map_mul,map_zero,map_one,map_pow,map_ofNat,vm_dot,vm_add,vm_cross,h.x,h.det] at e
  rw [dotProduct_add,h.frame.area_D _ _ h.vp h.qp h.vdp,
      h.frame.area_T _ _ h.vp h.qp (Cut.bp (k := k) (π := π)),← h.frame.q,dotProduct_comm _ (vm π k.Q)] at e
  simp only [k.XB,vm_add,vm_smul,dotProduct_add,dotProduct_smul,h.frame.bv,
    (dotProduct_comm (vm π k.Q) (vm π k.V)).trans h.vq,smul_zero] at e
  linear_combination e

theorem qdp : vm π k.Q ⬝ᵥ vm π (vd k.D k.P) = -π k.z - π k.s*π k.w*π k.τ := by
  have e := h.pairD (h.qp.trans (map_one π).symm)
  rw [Derivation.map_one_eq_zero,map_zero,h.dotP,h.qdq,Cut.bdq] at e
  linear_combination e - π k.z*h.wn

end Cut

namespace Motion

variable (m : k.Motion π σ)
include m

theorem vtp : vm π k.V ⬝ᵥ vm π (vd k.T k.P) = π k.τ - π k.s*π k.w*π k.z := by
  have e := m.pairT0 m.cut.vp
  rw [k.TV,m.now.toCut.dbp] at e
  linear_combination e

theorem qtp : vm π k.Q ⬝ᵥ vm π (vd k.T k.P) =
    -π k.speed - π k.s*π k.w*π k.phase := by
  have h := m.now.toCut
  have e := m.pairT (m.cut.qp.trans (map_one σ).symm)
  rw [Derivation.map_one_eq_zero,map_zero,h.dotP,m.qtq,m.btq] at e
  linear_combination e - π k.speed*h.wn

theorem Ts_area : π (k.T k.s) = -1 - vm π k.Q ⬝ᵥ vm π (vd k.X k.P) -
    2*π k.s*π k.speed - (π k.s^2*π k.w+π k.n)*π k.phase := by
  have h := m.now.toCut
  have e := m.pairT ((Cut.bp (k := k) (π := σ)).trans (map_mul σ _ _).symm)
  rw [h.dotP,m.qtb,m.btb,dmul,map_add,map_mul,map_mul,m.Tw,map_mul,map_mul,map_ofNat] at e
  have f := h.area_deriv
  rw [m.qtp] at f
  linear_combination f - π k.n * e -
    (π k.s*π k.speed + π k.n*π k.phase + π (k.T k.s))*h.wn

end Motion

namespace First

variable (j : k.First π)
include j

theorem Ds : π (k.D k.s) = -π k.h - 2*π k.n*π k.y := by
  have e := j.toCut.turn
  simp only [map_add,map_sub,map_mul,map_ofNat,j.c,j.d] at e
  linear_combination e

theorem qc : vm π k.Q ⬝ᵥ vm π k.C = -π k.z - π k.s*π k.w*π k.τ := by
  rw [j.toCut.C,j.c,zero_smul,sub_zero,dotProduct_add,dotProduct_smul,
    j.toCut.qb, smul_zero,add_zero,j.toCut.qdp]

theorem bc : vm π k.B ⬝ᵥ vm π k.C = 2*π k.I - π k.τ + π k.s*π k.w*π k.z := by
  have h := j.toCut
  rw [h.C,j.c,zero_smul,sub_zero,dotProduct_add,dotProduct_smul,h.frame.bb,smul_eq_mul,
    h.bdp,j.Ds,y,map_sub]
  linear_combination (2*π k.I - 2*π k.τ)*h.wn

def cp (k : Surface A) : A := -k.z*k.n - 2*k.s*k.y + k.s^2*k.w*k.z

theorem cp_eq : π (k.C ⬝ᵥ k.P) = π (cp k) := by
  have h := j.toCut
  rw [vm_dot,h.dotP,j.qc,j.bc]
  simp only [cp,y,map_sub,map_add,map_neg,map_mul,map_pow,map_ofNat]
  linear_combination -π k.s*π k.τ*h.wn

theorem cc : vm π k.C ⬝ᵥ vm π k.C = 1 +
    (π k.z^2 + (2*π k.I-π k.τ)^2)*π k.n + 4*π k.s*π k.I*π k.z +
    π k.s^2*π k.w*(π k.z^2+π k.τ^2) := by
  have h := j.toCut
  rw [h.frame.split _ _,h.vc,j.qc,j.bc]
  linear_combination (4*π k.s*π k.I*π k.z + π k.s^2*π k.w*(π k.z^2+π k.τ^2))*h.wn

end First

end QS.SliceDrift.Surface
