module

public import QS.Proofs.AlgLargeTiltFlat
import Mathlib.Tactic.Ring

/-! Quadratic part of E s on the moving y-axis. The discarded
terms are off the section or of order at least three. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

open Slot

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

def spinQ (z : Slot → Slot → A) :=
  (6:ℂ) • z U V + (56:ℂ) • z U b + (8:ℂ) • z U s + (84:ℂ) • z U v +
  (12:ℂ) • z V a + (192:ℂ) • z a b + (128:ℂ) • z a s +
  (208:ℂ) • z a v + (144:ℂ) • z b u + (64:ℂ) • z s u

def spinC (z : Slot → Slot → Slot → A) :=
  (-2:ℂ) • z U V a - (32:ℂ) • z U a v - (16:ℂ) • z U b u - (64:ℂ) • z U u v +
  (2:ℂ) • z V V b - (8:ℂ) • z V a a + (8:ℂ) • z V b b + (32:ℂ) • z V b v +
  (320:ℂ) • z a b u - (64:ℂ) • z b b v

theorem Rel.spin_map {R : A → B → Prop} (r : Rel R)
    {z : Slot → Slot → A} {w : Slot → Slot → B} (e : ∀ i j, R (z i j) (w i j)) :
    R (spinQ z) (spinQ w) := by
  unfold spinQ
  repeat' first | apply r.add | apply r.scale | exact e _ _

theorem Frame.spin_form (p : Frame A) :
    p.spin 0 = -16*(5*p.b+9*p.s+5*p.v)-spinQ (product2 p.val p.val)-spinC (product3 p.val) := by
  simp only [Frame.spin,spinQ,spinC,product2,product3,Frame.val,
    Algebra.smul_def,map_ofNat,map_neg]
  ring

theorem Frame.spin2 (p : Frame A) (w : A) : spinQ (product2 p.val p.val) ∈ p.normal w^2 := by
  have e (i j) : product2 p.val p.val i j ∈ p.normal w^2 := mul2 (p.nval w i) (p.nval w j)
  unfold spinQ
  repeat' first | exact e _ _ | apply add_mem | apply scale_mem

theorem Frame.spin3 (p : Frame A) (w : A) : spinC (product3 p.val) ∈ p.normal w^3 := by
  have e (i j k) : product3 p.val i j k ∈ p.normal w^3 := mul3 (p.nval w i) (p.nval w j) (p.nval w k)
  unfold spinC
  repeat' first | exact e _ _ _ | apply add_mem | apply sub_mem | apply scale_mem

namespace Flat

variable {p : Frame A} {E : Derivation ℂ A A} {h : ℂ} {w : A} (f : Flat p E h w)

theorem spin_rest :
    16*(E p.s-(5*p.b+9*p.s+5*p.v))+f.z-spinQ (product2 p.val p.val) ∈ p.rest w 1 := by
  have u := sub_mem (show spinC (product3 p.val) ∈ p.rest w 1 from Ideal.mem_sup_right (p.spin3 w))
    (p.off_rest w f.ds)
  rw [p.spin_form] at u
  convert u using 1
  ring

include f

theorem spin_first : E p.s-(5*p.b+9*p.s+5*p.v) ∈ p.rest w 0 := by
  rw [p.rest_zero]
  have u := add_mem (p.rest_le w 1 f.spin_rest) (p.spin2 w)
  rw [sub_add_cancel] at u
  apply divided (n := 16)
  simpa only [add_sub_cancel_right] using
    sub_mem (Ideal.mem_sup_right u) (Ideal.mem_sup_left (f.spin.side_basic (w := w)))

theorem u_form : E p.u-2*p.u = 2*((f.ρ-1)*p.u)-2*(p.a*p.u)+2*(p.b*p.v) := by
  rw [f.du]; ring

theorem v_form : E p.v-2*p.v = 2*((f.ρ-1)*p.v)-2*(p.a*p.v)-2*(p.b*p.u) := by
  rw [f.dv]; ring

theorem U_form : E (p.y*p.u)-6*(p.y*p.u) =
    2*((f.ρ-1)*(p.y*p.u))+2*(p.a*(p.y*p.u))-4*(p.u*(p.y*p.u))+2*(p.b*(p.y*p.v)) := by
  rw [E.leibniz,smul_eq_mul,smul_eq_mul,f.dy,f.du]; ring

theorem V_form : E (p.y*p.v)-6*(p.y*p.v) =
    2*((f.ρ-1)*(p.y*p.v))+2*(p.a*(p.y*p.v))-4*(p.u*(p.y*p.v))-2*(p.b*(p.y*p.u)) := by
  rw [E.leibniz,smul_eq_mul,smul_eq_mul,f.dy,f.dv]; ring

theorem b_form : E p.b-2*(p.b-p.s) = 2*((f.ρ-1)*p.b) := by rw [f.db]; ring

theorem linear_u : E p.u-2*p.u ∈ p.normal w^2 := by
  rw [f.u_form]
  exact add_mem (sub_mem (Ideal.mul_mem_left _ _ (mul2 (offN f.rate) (p.nu w)))
    (Ideal.mul_mem_left _ _ (mul2 (p.na w) (p.nu w))))
    (Ideal.mul_mem_left _ _ (mul2 (p.nb w) (p.nv w)))

theorem linear_v : E p.v-2*p.v ∈ p.normal w^2 := by
  rw [f.v_form]
  exact sub_mem (sub_mem (Ideal.mul_mem_left _ _ (mul2 (offN f.rate) (p.nv w)))
    (Ideal.mul_mem_left _ _ (mul2 (p.na w) (p.nv w))))
    (Ideal.mul_mem_left _ _ (mul2 (p.nb w) (p.nu w)))

theorem linear_U : E (p.y*p.u)-6*(p.y*p.u) ∈ p.normal w^2 := by
  rw [f.U_form]
  exact add_mem (sub_mem (add_mem (Ideal.mul_mem_left _ _ (mul2 (offN f.rate) (p.nU w)))
    (Ideal.mul_mem_left _ _ (mul2 (p.na w) (p.nU w))))
    (Ideal.mul_mem_left _ _ (mul2 (p.nu w) (p.nU w))))
    (Ideal.mul_mem_left _ _ (mul2 (p.nb w) (p.nV w)))

theorem linear_V : E (p.y*p.v)-6*(p.y*p.v) ∈ p.normal w^2 := by
  rw [f.V_form]
  exact sub_mem (sub_mem (add_mem (Ideal.mul_mem_left _ _ (mul2 (offN f.rate) (p.nV w)))
    (Ideal.mul_mem_left _ _ (mul2 (p.na w) (p.nV w))))
    (Ideal.mul_mem_left _ _ (mul2 (p.nu w) (p.nV w))))
    (Ideal.mul_mem_left _ _ (mul2 (p.nb w) (p.nU w)))

theorem linear_b : E p.b-2*(p.b-p.s) ∈ p.normal w^2 := by
  rw [f.b_form]
  exact Ideal.mul_mem_left _ _ (mul2 (offN f.rate) (p.nb w))

end Flat
end
end QS.LargeTilt
