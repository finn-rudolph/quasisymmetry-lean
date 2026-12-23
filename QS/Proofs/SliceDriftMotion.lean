module

public import QS.Proofs.SliceDriftTurn
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The frame evolution under binormal motion, modulo first-order errors.
Only two time differentiations of the cut identities are needed as
types of operations, namely on scalar functions and on their pairings. -/

@[expose] public section

namespace QS.SliceDrift.Surface

open Matrix

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]

def speed (k : Surface A) : A := -k.D k.τ - 2*k.z*k.τ
def phase (k : Surface A) : A := k.D k.z + k.z^2 - k.τ^2

structure Motion (k : Surface A) (π : A →+* R) (σ : A →+* S) : Prop where
  now : k.First π
  cut : k.Cut σ
  time : ∀ {a b}, σ a = σ b → π (k.T a) = π (k.T b)

namespace Motion

variable {k : Surface A} {π : A →+* R} {σ : A →+* S} (m : k.Motion π σ)

include m

theorem pairT {U Z : Vec A} {a : A} (e : vm σ U ⬝ᵥ vm σ Z = σ a) :
    vm π (vd k.T U) ⬝ᵥ vm π Z + vm π U ⬝ᵥ vm π (vd k.T Z) = π (k.T a) := by
  have hh := m.time (a := U ⬝ᵥ Z) (b := a) (by rw [vm_dot,e])
  rw [vd_dot,map_add,vm_dot,vm_dot] at hh
  exact hh

theorem pairT0 {U Z : Vec A} (e : vm σ U ⬝ᵥ vm σ Z = 0) :
    vm π (vd k.T U) ⬝ᵥ vm π Z + vm π U ⬝ᵥ vm π (vd k.T Z) = 0 := by
  rw [← map_zero σ] at e
  simpa only [map_zero] using m.pairT e

theorem dbdq : vm π (vd k.D k.B) ⬝ᵥ vm π (vd k.D k.Q) = 0 := by
  have h := m.now.toCut
  rw [h.frame.split _ _,h.vdb,h.qdb,h.qdq,Cut.bdb,Cut.bdq]
  ring

theorem dbdb : vm π (vd k.D k.B) ⬝ᵥ vm π (vd k.D k.B) =
    π k.w*(π k.z^2+π k.τ^2) := by
  have h := m.now.toCut
  rw [h.frame.split _ _,h.vdb,h.qdb,Cut.bdb]
  linear_combination π k.w*(π k.z^2+π k.τ^2)*h.wn

theorem qtq : vm π k.Q ⬝ᵥ vm π (vd k.T k.Q) = π k.w*π k.speed := by
  have h := m.now.toCut
  have he := h.pairD (a := -(k.w*k.τ)) (U := k.Q) (Z := vd k.D k.B)
    (by rw [h.qdb,map_neg,map_mul])
  rw [dotProduct_comm _ (vm π (vd k.D k.B)), m.dbdq, ← k.dTQ,map_neg,dmul,k.Dw] at he
  simp only [map_neg,map_mul,map_add,map_ofNat] at he
  simp only [speed,map_neg,map_mul,map_sub,map_ofNat]
  linear_combination he

theorem btq : vm π k.B ⬝ᵥ vm π (vd k.T k.Q) = π k.w*π k.phase := by
  have h := m.now.toCut
  have he := h.pairD ((Cut.bdb (k := k) (π := π)).trans (map_mul π _ _).symm)
  rw [m.dbdb, ← k.dTQ,dmul,k.Dw] at he
  simp only [map_mul,map_add,map_ofNat] at he
  simp only [phase,map_sub,map_add,map_pow]
  linear_combination he

theorem Tw : π (k.T k.w) = π (2*k.w*k.speed) := by
  have e := m.pairT m.cut.frame.qq
  rw [dotProduct_comm _ (vm π k.Q),m.qtq] at e
  rw [map_mul,map_mul,map_ofNat]
  linear_combination -e

theorem btb : vm π k.B ⬝ᵥ vm π (vd k.T k.B) = π k.w*π k.speed := by
  have e := m.Tw
  unfold w at e
  rw [vd_dot,dotProduct_comm _ k.B,map_add,vm_dot,map_mul,map_mul,map_ofNat] at e
  apply k.cancel_two π
  change _ = 2 * (π (k.B ⬝ᵥ k.B) * π k.speed)
  linear_combination e

theorem qtb : vm π k.Q ⬝ᵥ vm π (vd k.T k.B) = -(π k.w*π k.phase) := by
  have e := m.pairT0 m.cut.qb
  rw [dotProduct_comm _ (vm π k.B),m.btq] at e
  linear_combination e

theorem vtb : vm π k.V ⬝ᵥ vm π (vd k.T k.B) = -(π k.w*π k.z) := by
  have e := m.pairT0 m.cut.vb
  rw [k.TV,dotProduct_comm _ (vm π k.B),Cut.bdb] at e
  linear_combination e

theorem Tz : π (k.T k.z) = π (k.D k.speed) := by
  have e := m.now.diff m.Tw
  rw [← k.tx,k.Dw,dmul,dmul,dmul,dmul,k.Dw] at e
  simp only [map_add,map_mul,dnum,map_zero,m.Tw,map_ofNat] at e
  apply k.cancel_w π
  apply k.cancel_two π
  linear_combination e

theorem dbtq : vm π (vd k.D k.B) ⬝ᵥ vm π (vd k.T k.Q) =
    π k.w*(π k.z*π k.phase - π k.τ*π k.speed) := by
  have h := m.now.toCut
  rw [h.frame.split _ _, h.vdb,h.qdb,Cut.bdb,m.qtq,m.btq]
  linear_combination π k.w*(π k.z*π k.phase - π k.τ*π k.speed)*h.wn

theorem tbdq : vm π (vd k.T k.B) ⬝ᵥ vm π (vd k.D k.Q) =
    π k.w^2*π k.z - π k.w*(π k.z*π k.phase - π k.τ*π k.speed) := by
  have h := m.now.toCut
  rw [h.frame.split _ _, m.vtb,m.qtb,m.btb,h.vdq,h.qdq,Cut.bdq]
  linear_combination -π k.w*(π k.z*π k.phase - π k.τ*π k.speed)*h.wn

theorem Tτ : π (k.T k.τ) = π (k.D k.phase + k.w*k.z) := by
  have h := m.now.toCut
  have e := h.pairD (m.btq.trans (map_mul π _ _).symm)
  rw [m.dbtq,dmul,k.Dw] at e
  simp only [map_add,map_mul,map_ofNat] at e
  have b := congrArg (fun x => π (k.T x)) k.dot_DQ
  simp only [dmul,vd_dot,vd_commute k.T k.Q k.D k.tx,map_mul,map_add,vm_dot,m.tbdq,m.Tw,map_ofNat] at b
  rw [map_add,map_mul]
  apply k.cancel_w π
  linear_combination e - b

theorem Ty : π (k.T k.y) = π (k.D k.phase + k.w*k.z) := by
  rw [y,map_sub,k.TI,sub_zero,m.Tτ]

end Motion

end QS.SliceDrift.Surface
