module

public import QS.Lib.AlgLargeTiltZero
import Mathlib.Tactic.Ring

/-! The homogeneous pieces of 16R in the zero profile. Group y with
u or v first. The same multilinear forms apply to initial terms,
exponential polynomials and first variations. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

inductive Slot
  | u | v | U | V | a | b | s

open Slot

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

def Frame.val (p : Frame A) : Slot → A
  | .u => p.u
  | .v => p.v
  | .U => p.y*p.u
  | .V => p.y*p.v
  | .a => p.a
  | .b => p.b
  | .s => p.s

def product2 (x y : Slot → A) (i j : Slot) := x i*y j
def product3 (x : Slot → A) (i j k : Slot) := x i*x j*x k
def product4 (x : Slot → A) (i j k l : Slot) := x i*x j*x k*x l

def quad (h : ℂ) (z : Slot → Slot → A) :=
  (16*h+6) • z U U + (96:ℂ) • z U a - (116:ℂ) • z U u + (16*h) • z V V -
  (20:ℂ) • z V b + (40:ℂ) • z V s - (16:ℂ) • z V v + (160:ℂ) • z a a -
  (784:ℂ) • z a u - (112:ℂ) • z b b - (64:ℂ) • z b s - (208:ℂ) • z b v +
  (64:ℂ) • z s s - (192:ℂ) • z s v + (256:ℂ) • z u u - (336:ℂ) • z v v

/-- Ten times the nonlinear part of (E−1)(a+u+3yu/10), E=−2δ. -/
def drift (z : Slot → Slot → A) :=
  (11:ℂ) • z U a - (12:ℂ) • z U u + z V b + (40:ℂ) • z a a -
    (60:ℂ) • z a u + (20:ℂ) • z b v

def cube (z : Slot → Slot → Slot → A) :=
  (-26:ℂ) • z U U a - (20:ℂ) • z U U u + (2:ℂ) • z U V b - (20:ℂ) • z U V v -
  (176:ℂ) • z U a a - (80:ℂ) • z U a u - (24:ℂ) • z U b b - (16:ℂ) • z U b s -
  (24:ℂ) • z U b v + (72:ℂ) • z U u u - (184:ℂ) • z U v v + (24:ℂ) • z V a b +
  (16:ℂ) • z V a s + (56:ℂ) • z V a v - (256:ℂ) • z a a a - (640:ℂ) • z a a u -
  (256:ℂ) • z a b b + (96:ℂ) • z a b v + (448:ℂ) • z a s v + (576:ℂ) • z a u u -
  (416:ℂ) • z a v v - (160:ℂ) • z b b u - (64:ℂ) • z b s u - (1248:ℂ) • z b u v -
  (1024:ℂ) • z s u v + (320:ℂ) • z u u u - (320:ℂ) • z u v v

def fourth (z : Slot → Slot → Slot → Slot → A) :=
  (8:ℂ) • z U U a a + (12:ℂ) • z U U a u - (12:ℂ) • z U U b v +
  (48:ℂ) • z U U u u + (48:ℂ) • z U U v v - (8:ℂ) • z U V a b +
  (12:ℂ) • z U V a v + (96:ℂ) • z U a a a + (64:ℂ) • z U a b v +
  (384:ℂ) • z U a u u + (256:ℂ) • z U a v v + (80:ℂ) • z U b b u -
  (64:ℂ) • z U b u v + (64:ℂ) • z U u u u + (576:ℂ) • z U u v v -
  (12:ℂ) • z V V b v - (32:ℂ) • z V a a b + (48:ℂ) • z V a a v -
  (64:ℂ) • z V b v v + (256:ℂ) • z a a a a - (64:ℂ) • z a a a u +
  (704:ℂ) • z a a b v + (1024:ℂ) • z a a v v + (64:ℂ) • z a b b u -
  (1664:ℂ) • z a b u v + (1408:ℂ) • z a u u u - (896:ℂ) • z a u v v +
  (64:ℂ) • z b b b v - (128:ℂ) • z b b u u + (256:ℂ) • z b b v v -
  (1152:ℂ) • z b u u v + (128:ℂ) • z b v v v - (512:ℂ) • z u u u u +
  (512:ℂ) • z u u v v

-- Check the regrouping against the entire section equation in one identity.
set_option maxHeartbeats 850000 in
theorem grouping (p : Frame A) (w : A) (h : ℂ) :
    p.pressure 0 (algebraMap ℂ A h) w = -36*(10*p.a+10*p.u+3*(p.y*p.u))-12*w+
      quad h (product2 p.val p.val)+cube (product3 p.val)+fourth (product4 p.val) := by
  simp only [Frame.pressure,quad,cube,fourth,product2,product3,product4,Frame.val,
    Algebra.smul_def,map_add,map_mul,map_ofNat,map_neg]
  ring

structure Rel (R : A → B → Prop) : Prop where
  add : ∀ {x y a b}, R x a → R y b → R (x+y) (a+b)
  sub : ∀ {x y a b}, R x a → R y b → R (x-y) (a-b)
  scale : ∀ (c : ℂ) {x y}, R x y → R (c • x) (c • y)

namespace Rel

variable {R : A → B → Prop} (r : Rel R)

include r

theorem quad_map {z : Slot → Slot → A} {w : Slot → Slot → B} (h : ℂ)
    (e : ∀ i j, R (z i j) (w i j)) : R (quad h z) (quad h w) := by
  unfold quad
  repeat' first | apply r.add | apply r.sub | apply r.scale | exact e _ _

theorem drift_map {z : Slot → Slot → A} {w : Slot → Slot → B}
    (e : ∀ i j, R (z i j) (w i j)) : R (drift z) (drift w) := by
  unfold drift
  repeat' first | apply r.add | apply r.sub | apply r.scale | exact e _ _

theorem cube_map {z : Slot → Slot → Slot → A} {w : Slot → Slot → Slot → B}
    (e : ∀ i j k, R (z i j k) (w i j k)) : R (cube z) (cube w) := by
  unfold cube
  repeat' first | apply r.add | apply r.sub | apply r.scale | exact e _ _ _

end Rel

theorem scale_mem {I : Ideal A} {x : A} (c : ℂ) (hx : x ∈ I) : c • x ∈ I := by
  rw [Algebra.smul_def]; exact I.mul_mem_left _ hx

theorem quad_mem {I : Ideal A} {z : Slot → Slot → A} (h : ℂ)
    (e : ∀ i j, z i j ∈ I) : quad h z ∈ I := by
  unfold quad
  repeat' first | apply add_mem | apply sub_mem | apply scale_mem | exact e _ _

theorem cube_mem {I : Ideal A} {z : Slot → Slot → Slot → A}
    (e : ∀ i j k, z i j k ∈ I) : cube z ∈ I := by
  unfold cube
  repeat' first | apply add_mem | apply sub_mem | apply scale_mem | exact e _ _ _

theorem fourth_mem {I : Ideal A} {z : Slot → Slot → Slot → Slot → A}
    (e : ∀ i j k l, z i j k l ∈ I) : fourth z ∈ I := by
  unfold fourth
  repeat' first | apply add_mem | apply sub_mem | apply scale_mem | exact e _ _ _ _

end
end QS.LargeTilt
