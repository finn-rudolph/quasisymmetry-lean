module

public import QS.Proofs.SliceDriftSurface
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The twist equation in the corrected chart. The mixed H derivatives
must be retained here, because this row is differentiated in t. -/

@[expose] public section

namespace QS.SliceDrift.Surface.Cut

open Matrix

variable {A R : Type*} [CommRing A] [CommRing R] {k : Surface A} {π : A →+* R}
  (h : k.Cut π)
include h

theorem wn : π k.w*π k.n = 1 := h.frame.wn

omit h in
theorem bp : vm π k.B ⬝ᵥ vm π k.P = π k.s*π k.w := by
  rw [← vm_dot, k.dot_P, map_mul]

omit h in
theorem bdb : vm π k.B ⬝ᵥ vm π (vd k.D k.B) = π k.w*π k.z := by
  rw [← vm_dot, k.dot_DB, map_mul]

omit h in
theorem bdq : vm π k.B ⬝ᵥ vm π (vd k.D k.Q) = π k.w*π k.τ := by
  rw [← vm_dot, k.dot_DQ, map_mul]

theorem pairD {U Z : Vec A} {a : A} (e : vm π U ⬝ᵥ vm π Z = π a) :
    vm π (vd k.D U) ⬝ᵥ vm π Z + vm π U ⬝ᵥ vm π (vd k.D Z) = π (k.D a) := by
  have hh := h.diff (a := U ⬝ᵥ Z) (b := a) (by rw [vm_dot,e])
  rw [vd_dot,map_add,vm_dot,vm_dot] at hh
  exact hh

theorem pair0 {U Z : Vec A} (e : vm π U ⬝ᵥ vm π Z = 0) :
    vm π (vd k.D U) ⬝ᵥ vm π Z + vm π U ⬝ᵥ vm π (vd k.D Z) = 0 := by
  rw [← map_zero π] at e
  simpa only [map_zero] using h.pairD e

theorem vdq : vm π k.V ⬝ᵥ vm π (vd k.D k.Q) = -π k.w := by
  have e := h.pair h.vq
  rw [h.frame.qq] at e
  linear_combination e

theorem qdq : vm π k.Q ⬝ᵥ vm π (vd k.D k.Q) = π k.w*π k.z := by
  have e := h.pairD h.frame.qq
  rw [dotProduct_comm _ (vm π k.Q),k.Dw,map_mul,map_mul,map_ofNat] at e
  apply k.cancel_two π
  linear_combination e

theorem qdb : vm π k.Q ⬝ᵥ vm π (vd k.D k.B) = -(π k.w*π k.τ) := by
  have e := h.pair0 h.qb
  rw [dotProduct_comm _ (vm π k.B),Cut.bdq] at e
  linear_combination e

theorem dbp : vm π (vd k.D k.B) ⬝ᵥ vm π k.P = -π k.τ + π k.s*π k.w*π k.z := by
  rw [h.frame.split _ (vm π k.P),h.vp,h.qp,Cut.bp,h.qdb,Cut.bdb]
  linear_combination (-π k.τ + π k.s*π k.w*π k.z)*h.wn

theorem bdp : vm π k.B ⬝ᵥ vm π (vd k.D k.P) =
    π k.w*π (k.D k.s) + π k.τ + π k.s*π k.w*π k.z := by
  have e := h.pairD ((Cut.bp (k := k) (π := π)).trans (map_mul π _ _).symm)
  rw [h.dbp,dmul,k.Dw] at e
  simp only [map_add,map_mul,map_ofNat] at e
  linear_combination e

theorem pp : vm π k.P ⬝ᵥ vm π k.P = π k.w*π k.r := by
  rw [h.frame.split _ _, h.vp,h.qp,Cut.bp,Surface.r,map_add,map_pow,map_pow]
  linear_combination (π k.s^2*π k.w - π k.n)*h.wn

theorem twist_raw : vm π k.C ⬝ᵥ vm π k.B - vm π (vd k.T k.W) ⬝ᵥ vm π k.P =
    2*π k.I := by
  have hx := congrArg (fun a => π (k.X a)) k.covB
  have ht := congrArg (fun a => π (k.T a)) k.covP
  simp only [map_add,map_sub,dmul,dsq,vd_dot,k.XB,k.Xx,k.Xu,k.Tx,k.Ta,Derivation.map_one_eq_zero,
    map_zero,map_one,map_pow,map_ofNat,map_mul,vm_dot,h.W,h.vv,h.vb,h.vp,
    h.x,h.u,h.b,h.a,dotProduct_add,dotProduct_smul,smul_eq_mul] at hx ht
  unfold Surface.C
  linear_combination hx - ht + h.force

theorem turn : π (k.D k.s + k.h - 2*k.s*k.T k.b + k.r*k.T k.u + 2*k.n*k.y) = 0 := by
  have e := h.twist_raw
  rw [h.C,h.TW] at e
  simp only [add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (vm π (vd k.D k.P)) (vm π k.B), dotProduct_comm (vm π k.P) (vm π k.B),
    Cut.bp,h.pp,h.frame.bb,h.bdp,h.dbp] at e
  apply k.cancel_w π
  simp only [Surface.y,map_sub,map_add,map_mul,map_ofNat]
  linear_combination e + (2*π k.τ - 2*π k.I)*h.wn

end QS.SliceDrift.Surface.Cut
