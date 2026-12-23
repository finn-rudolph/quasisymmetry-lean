module

public import QS.Lib.ActiveClockFieldOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted equations at a pole of Y. The comparable scales below
one half include both a possible pole and the small U,V alternative. -/

@[expose] public section

namespace QS.ActiveClock

open MomentField

variable {K : Type*} [Field K] {o : K → ℚ} {a b : K} {t v : ℚ}

theorem Higher.cancel_at (ho : IsOrder o) (ha : a ≠ 0) (he : o a = t)
    (h : Higher o (a * b) (t+v)) : Higher o b v := by
  by_cases hn : b = 0
  · exact Or.inl hn
  have hh := h.resolve_left (mul_ne_zero ha hn)
  rw [ho.mul _ _ ha hn, he] at hh
  exact Or.inr (lt_of_add_lt_add_left hh)

theorem Higher.product (ho : IsOrder o) (h : Higher o (a * b) (t+v)) :
    Higher o a t ∨ Higher o b v := by
  by_contra! hn
  obtain ⟨ha, ha'⟩ := not_or.mp hn.1
  obtain ⟨hb, hb'⟩ := not_or.mp hn.2
  have hh := h.resolve_left (mul_ne_zero ha hb)
  rw [ho.mul _ _ ha hb] at hh
  linarith

theorem Higher.times (h : Higher o a t) (ho : IsOrder o) (hb : OrdGe o b 0) :
    Higher o (a * b) t := by simpa only [add_zero] using h.mul_ge ho hb

theorem Higher.exact_false (h : Higher o a t) (hn : a ≠ 0) (he : o a = t) : False :=
  he.not_gt (h.resolve_left hn)

namespace Torsion

/-- The required consequences of the projective Riccati equation, the
Q₂ solve and the C row. Constants P and N are Dk/k and n/k². -/
structure Plane (o : K → ℚ) (U V H N P : K) : Prop where
  order : IsOrder o
  rats : ∀ q : ℚ, (q : K) ≠ 0 → o (q : K) = 0
  hne : H ≠ 0
  oh : o H = 1
  nne : N ≠ 0
  on : o N = 0
  op : P ≠ 0 → o P = 0
  ric : ∀ t v : ℚ, t ≤ 1/2 → v ≤ 1/2 → OrdGe o U t → OrdGe o V v →
    Higher o (U * (U - (1 - (t : K))*V) + 2*N*H) (t+v)
  quad : ∀ t : ℚ, t ≤ 1/2 → OrdGe o U t → OrdGe o V t →
    Higher o (U^2 + 5*U*V - (6-2*(t : K))*V^2 + 8*P*H*U^3 + 3*N*H) (t+t)
  slope : V ≠ 0 → o V = -1 → Higher o (U - 2*V) (-1) →
    Higher o (608*P*(H*V) + 17) 0
  center : OrdGe o U 0 → OrdGe o V 0 → Higher o (U-V) 0 →
    Higher o (U^2*(U^2+1)) 0
  half : OrdGe o U (1/2) → OrdGe o V (1/2) →
    Higher o (5*U^2 + 13*U*V + 10*N*H) 1

namespace Plane

variable {U V H N P : K} (p : Plane o U V H N P)
include p

theorem rat (q : ℚ) : OrdGe o (q : K) 0 :=
  or_iff_not_imp_left.mpr fun hn => (p.rats q hn).ge

theorem num (n : ℕ) : OrdGe o (n : K) 0 := by simpa using p.rat n

theorem unit [CharZero K] {n : ℕ} (hn : n ≠ 0) : o (n : K) = 0 := by
  simpa using p.rats n (by simpa)

theorem P_ge : OrdGe o P 0 := or_iff_not_imp_left.mpr fun hn => (p.op hn).ge

theorem NH (m : ℕ) : OrdGe o (m * N * H) 1 := by
  simpa using p.order.ge_mul (p.order.ge_mul (p.num m) (OrdGe.of_eq p.on)) (OrdGe.of_eq p.oh)

theorem cubic (hu : OrdGe o U t) : OrdGe o (8*P*H*U^3) (1 + 3*t) := by
  have hh := p.order.ge_mul (p.order.ge_mul (p.order.ge_mul (p.num 8) p.P_ge)
    (OrdGe.of_eq p.oh)) (p.order.ge_pow hu 3)
  simpa only [Nat.cast_ofNat, zero_add] using hh

theorem ric_leading (ht : t ≤ 1/2) (hv : v ≤ 1/2) (hs : t + v < 1)
    (hu : OrdGe o U t) (hw : OrdGe o V v) :
    Higher o (U * (U - (1 - (t : K))*V)) (t+v) := by
  have h₁ : OrdGe o (2*N*H) 1 := p.NH 2
  simpa only [add_sub_cancel_right] using
    (p.ric t v ht hv hu hw).sub p.order (Higher.of_ge h₁ hs)

theorem quad_leading (ht : t < 1/2) (hu : OrdGe o U t) (hw : OrdGe o V t) :
    Higher o (U^2 + 5*U*V - (6-2*(t : K))*V^2 + 8*P*H*U^3) (t+t) := by
  have h₁ : OrdGe o (3*N*H) 1 := p.NH 3
  simpa only [add_sub_cancel_right] using
    (p.quad t ht.le hu hw).sub p.order (Higher.of_ge h₁ (by linarith))

theorem regular_quad (ht : t < 1/2) (hu : OrdGe o U t) (hw : OrdGe o V t)
    (hc : Higher o (8*P*H*U^3) (t+t)) :
    Higher o (U^2 + 5*U*V - (6-2*(t : K))*V^2) (t+t) := by
  simpa only [add_sub_cancel_right] using (p.quad_leading ht hu hw).sub p.order hc

theorem scale {u v : K} {r : ℚ} (hu : Higher o u r) (hv : OrdGe o v 0) :
    Higher o (v*u) r := by rw [mul_comm]; exact hu.times p.order hv

theorem rat_cancel [CharZero K] {q : ℚ} (hq : q ≠ 0) {u : K}
    (hu : Higher o ((q : K)*u) t) : Higher o u t :=
  Higher.cancel p.order (Rat.cast_ne_zero.mpr hq) (p.rats _ (Rat.cast_ne_zero.mpr hq)) hu

end Plane

end Torsion

end QS.ActiveClock
