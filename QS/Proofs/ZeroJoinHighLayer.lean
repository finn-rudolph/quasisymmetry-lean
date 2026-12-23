module

public import QS.Proofs.ZeroJoinHighWronskian
public import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Extract the first potentially nonzero coefficient of the observation
minor. Z is the full ring in order zero, and the vanishing ideal along
the join in order one. Y takes that coefficient. -/

@[expose] public section

namespace QS.Meridian.High

variable {R K : Type} [CommRing R] [Field K]

structure Layer (R K : Type) [CommRing R] [Field K] where
  g : Block R
  J : R
  H : R
  c : R
  T : R →+ R
  p : R →+* K
  D : K →+ K
  Z : Ideal R
  Y : R →+ K
  F : K
  L : K
  prod : ∀ a b, D (a*b) = D a*b+a*D b
  shift : ∀ a, T (c*a) = c*T a
  smooth : ∀ a ∈ Z, T a ∈ Z
  coeff : ∀ a b, b ∈ Z → Y (a*b) = p a * Y b
  minor : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, ∀ d ∈ Z,
    a*d-b*c = 0 → Y a * Y d - Y b * Y c = 0
  dp : ∀ a, p (g.d*T a) = p g.i * D (p a)
  dy : ∀ a ∈ Z, Y (g.d*T a) = p g.i * D (Y a)
  pa : p g.a = 0
  pb : p g.b = 0
  pt : p g.t = 0
  pm : p g.m = 0
  zH : H - c*J ∈ Z
  yH : Y (H - c*J) = F*p J
  zw : c*(g.t - g.a - c*g.b) ∈ Z
  yw : Y (c*(g.t - g.a - c*g.b)) = L
  zr : -(c*c*g.m) ∈ Z
  yr : Y (-(c*c*g.m)) = L

namespace Layer

variable (h : Layer R K)
open Row

def w (l : Row R) := l.w - h.c*l.s
def r (l : Row R) := l.r - h.c*l.u
def Good (l : Row R) := h.w l ∈ h.Z ∧ h.r l ∈ h.Z
def out (l : Row R) : Row K where
  s := h.p l.s
  u := h.p l.u
  w := h.Y (h.w l) - h.F*h.p l.s
  r := h.Y (h.r l) - h.F*h.p l.u

theorem w_next (l : Row R) :
    h.w (l.next h.T h.g) = h.g.d*h.T (h.w l) +
      (h.g.t-h.c*h.g.b)*h.w l + l.s*(h.c*(h.g.t-h.g.a-h.c*h.g.b)) := by
  simp only [w,next,map_sub,h.shift]
  ring

theorem r_next (l : Row R) :
    h.r (l.next h.T h.g) = h.g.d*h.T (h.r l) + h.g.i*h.w l +
      (-(h.c*h.g.m))*h.r l + l.u*(-(h.c*h.c*h.g.m)) := by
  simp only [r,w,next,map_sub,h.shift]
  ring

theorem start : h.Good (initial h.J h.H) := by
  refine ⟨h.zH,?_⟩
  simpa only [r,initial,mul_zero,sub_zero] using h.Z.zero_mem

theorem out_start : h.out (initial h.J h.H) = initial (h.p h.J) 0 := by
  simp only [out,r,w,initial,h.yH,map_zero,mul_zero,sub_self]

variable {h} {l : Row R}
namespace Good

theorem step (hl : h.Good l) : h.Good (l.next h.T h.g) := by
  rw [Good,h.w_next,h.r_next]
  exact ⟨h.Z.add_mem (h.Z.add_mem (h.Z.mul_mem_left _ (h.smooth _ hl.1))
    (h.Z.mul_mem_left _ hl.1)) (h.Z.mul_mem_left _ h.zw),
    h.Z.add_mem (h.Z.add_mem (h.Z.add_mem (h.Z.mul_mem_left _ (h.smooth _ hl.2))
      (h.Z.mul_mem_left _ hl.1)) (h.Z.mul_mem_left _ hl.2)) (h.Z.mul_mem_left _ h.zr)⟩

theorem advance {M : K} (hl : h.Good l) (hm : h.L = h.p h.g.i * M) :
    h.out (l.next h.T h.g) = Row.advance h.D (h.p h.g.i) (h.D h.F + M) (h.out l) := by
  have hw : h.Y (h.w (l.next h.T h.g)) = h.p h.g.i*h.D (h.Y (h.w l)) + h.p l.s*h.L := by
    rw [h.w_next,map_add,map_add,h.dy _ hl.1,h.coeff _ _ hl.1,h.coeff _ _ h.zw,h.yw,
      map_sub,map_mul,h.pt,h.pb,mul_zero,sub_zero,zero_mul,add_zero]
  have hr : h.Y (h.r (l.next h.T h.g)) = h.p h.g.i*h.D (h.Y (h.r l)) +
      h.p h.g.i*h.Y (h.w l) + h.p l.u*h.L := by
    rw [h.r_next,map_add,map_add,map_add,h.dy _ hl.2,h.coeff _ _ hl.1,
      h.coeff _ _ hl.2,h.coeff _ _ h.zr,h.yr,map_neg,map_mul,h.pm,mul_zero,neg_zero,
      zero_mul,add_zero]
  have hs : h.p (l.next h.T h.g).s = h.p h.g.i*h.D (h.p l.s) := by
    rw [next,map_add,map_add,h.dp,map_mul,map_mul,h.pa,h.pb,mul_zero,mul_zero,add_zero,add_zero]
  have hu : h.p (l.next h.T h.g).u = h.p h.g.i*h.D (h.p l.u) + h.p l.s*h.p h.g.i := by
    rw [next,map_add,map_add,h.dp,map_mul,map_mul,h.pm,mul_zero,add_zero]
  simp only [out,Row.advance,hs,hu,hw,hr,hm,map_sub,h.prod]
  congr 1 <;> ring

theorem w_mem (hl : h.Good l) : h.J*l.w-h.H*l.s ∈ h.Z := by
  rw [show h.J*l.w-h.H*l.s = h.J*h.w l - l.s*(h.H-h.c*h.J) by unfold w; ring]
  exact h.Z.sub_mem (h.Z.mul_mem_left _ hl.1) (h.Z.mul_mem_left _ h.zH)

theorem wy (hl : h.Good l) : h.Y (h.J*l.w-h.H*l.s) = h.p h.J*(h.out l).w := by
  rw [show h.J*l.w-h.H*l.s = h.J*h.w l - l.s*(h.H-h.c*h.J) by unfold w; ring,
    map_sub,h.coeff _ _ hl.1,h.coeff _ _ h.zH,h.yH,out]
  ring

variable {q k : Row R}
theorem left_mem (hq : h.Good q) (hl : h.Good l) : left h.J h.H q l ∈ h.Z :=
  h.Z.sub_mem (h.Z.mul_mem_left _ hl.w_mem) (h.Z.mul_mem_left _ hq.w_mem)

theorem left_eq (hq : h.Good q) (hl : h.Good l) :
    h.Y (left h.J h.H q l) = h.p h.J*((h.out q).u*(h.out l).w-(h.out l).u*(h.out q).w) := by
  rw [left,map_sub,h.coeff _ _ hl.w_mem,h.coeff _ _ hq.w_mem,hq.wy,hl.wy]
  unfold out
  ring

theorem right_mem (hq : h.Good q) (hl : h.Good l) : right h.J q l ∈ h.Z := by
  have he : q.u*l.r - l.u*q.r = q.u*h.r l - l.u*h.r q := by unfold r; ring
  rw [right,he]
  exact h.Z.mul_mem_left _ (h.Z.sub_mem (h.Z.mul_mem_left _ hl.2) (h.Z.mul_mem_left _ hq.2))

theorem right_eq (hq : h.Good q) (hl : h.Good l) :
    h.Y (right h.J q l) = h.p h.J*((h.out q).u*(h.out l).r-(h.out l).u*(h.out q).r) := by
  have he : q.u*l.r - l.u*q.r = q.u*h.r l - l.u*h.r q := by unfold r; ring
  rw [right,he,h.coeff _ _ (h.Z.sub_mem (h.Z.mul_mem_left _ hl.2) (h.Z.mul_mem_left _ hq.2)),
    map_sub,h.coeff _ _ hl.2,h.coeff _ _ hq.2]
  unfold out
  ring

theorem pivot (hq : h.Good q) (hl : h.Good l) (hk : h.Good k) (hj : h.p h.J ≠ 0)
    (hp : Row.minor h.J h.H q l k = 0) : Row.pivot (h.out q) (h.out l) (h.out k) = 0 := by
  have he := h.minor _ (hq.left_mem hl) _ (hq.right_mem hl) _ (hq.left_mem hk) _ (hq.right_mem hk) hp
  rw [hq.left_eq hl,hq.right_eq hl,hq.left_eq hk,hq.right_eq hk] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hj)
  unfold Row.pivot
  linear_combination he

end Good

theorem obstruction {M : K} (hm : h.L = h.p h.g.i * M)
    (hi : h.p h.g.i ≠ 0) (hj : h.p h.J ≠ 0)
    (hz : Row.obstruction h.T h.g h.J h.H = 0) :
    3 * (h.D (h.D h.F + M))^2 - 2 * (h.D h.F + M) * h.D (h.D (h.D h.F + M)) = 0 := by
  have q := h.start.step
  have l := q.step
  exact Row.wronskian h.D h.prod _ _ hi hj _ _ _
    (by rw [← h.out_start]; exact h.start.advance hm)
    (q.advance hm) (l.advance hm) (q.pivot l l.step hj hz)

end Layer
end QS.Meridian.High
