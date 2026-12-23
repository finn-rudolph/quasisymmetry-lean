module

public import QS.Lib.ActiveClockFieldDirection
public import QS.Lib.ActiveClockFieldResidue
import Mathlib.Tactic.Ring

/-! From nilpotence to the actual direction in R/(e). -/

public section

namespace QS.ActiveClock.Polar

variable {R : Type*} [CommRing R] {x : ℕ → R} {e j : R} {D : Derivation ℤ R R}

@[expose] def Relation (x : ℕ → R) (j : R) :=
  direction (x 5) (x 12) (x 0) (x 43) (x 2 * x 1 ^ 2) (x 4) j (x 41 + j) = 0

theorem Relation.dvd (h : Relation (residue e x) (reduce e j)) :
    e ∣ direction (x 5) (x 12) (x 0) (x 43) (x 2 * x 1 ^ 2) (x 4) j (x 41 + j) := by
  rw [← reduce_zero]
  simpa only [Relation, direction, colP, colQ, colT, map_mul, map_pow, map_add, map_neg,
    map_sub, map_ofNat, residue] using h

theorem direction_factor (p Y k Z N x j y : R) :
    ∃ a, direction p Y k Z N x j y = (-128 * j * (p + j * Y) + y*a) * y := by
  refine ⟨(p+j*Y)*(y^2-12*j*y+4-24*k^2*Z) +
    (p-j*Y)*(y^2+4*j*y+20) + (-32*N*y-48*x+56*j*N), ?_⟩
  unfold direction colP colQ colT
  ring

namespace Radial

variable (r : Radial x e D)
include r

theorem nil (h : Signed (residue e x) (reduce e j)) (hd : D j = 0)
    (hr : Relation (residue e x) (reduce e j)) : ¬ IsUnit (x 41 + j) := by
  obtain ⟨d, hd'⟩ := reduce_derivation e D ⟨_, r.de⟩
  let z := residue e x
  let J := reduce e j
  have hm (i : ℕ) : d (z i) = reduce e (D (x i)) := hd' _
  have hj : d J = 0 := by rw [show d J = _ from hd' j, hd, map_zero]
  have hk : d (z 0) = 0 := (hm _).trans ((reduce_zero _ _).mpr r.dk)
  have hi : d (z 1) = 0 := (hm _).trans ((reduce_zero _ _).mpr r.di)
  have hn : d (z 2) = 0 := by rw [hm, r.dn, map_zero]
  have hx : d (z 4) = 0 := (hm _).trans ((reduce_zero _ _).mpr r.dx)
  have hN : d (z 2 * z 1 ^ 2) = 0 := by simp [hi, hn, Derivation.leibniz_pow]
  have hz : d (z 43) = -2 * z 43 := by
    rw [hm, r.dz, map_mul, map_neg, map_ofNat]; rfl
  have hw : d (z 41 + J) = 2 * (z 41 + J) := by
    rw [map_add, hj, add_zero, hm, r.dw, map_add, map_mul, map_sub, map_ofNat, map_mul,
      reduce_self, zero_mul, sub_zero, mul_add]
    exact congrArg (2*z 41 + ·) h.s
  have hp : d (z 5) = z 5 - (z 41 + J - J)*z 12 := by
    rw [add_sub_cancel_right, hm, r.dp, map_sub, map_mul]; rfl
  have hy : d (z 12) = z 12 + (z 41 + J - J)*z 5 := by
    rw [add_sub_cancel_right, hm, r.dy, map_add, map_mul]; rfl
  have he := direction_nil r.u_nat hr h.sq hj hk hN hx hz hw hp hy
  have hu := (((show IsUnit (64 : Reduction e) from r.u_nat 64 (by decide)).neg.mul
    (h.unit_n.mul (h.unit_k.pow 2))).mul ((unit_sqrt h.sq).pow 3))
  have h₀ := hu.mul_right_eq_zero.mp he
  intro ha
  have h₁ := (ha.map (reduce e)).pow 14
  rw [map_add] at h₁
  exact reduce_nontrivial e r.nonunit (h₁.mul_right_eq_zero.mp
    (by rw [mul_one]; exact h₀))

theorem axis (h : Signed (residue e x) (reduce e j)) (hj : j ^ 2 = -1) (hd : D j = 0)
    (hr : Relation (residue e x) (reduce e j)) : e ∣ x 41 + j := by
  have hu := ((show IsUnit (128 : R) from r.numbers 128 (by decide)).neg.mul
    (unit_sqrt hj)).mul (r.unit_B hj)
  have hn := r.nil h hd hr
  have he := hr.dvd
  obtain ⟨a, ha⟩ := direction_factor (x 5) (x 12) (x 0) (x 43) (x 2 * x 1 ^ 2)
    (x 4) j (x 41 + j)
  rw [ha, ← reduce_zero, map_mul] at he
  have hc : IsUnit (-128*j*(x 5 + j*x 12) + (x 41 + j)*a) := by
    apply (r.units _ (-((x 41 + j)*a)) (by rw [add_neg_cancel_right]; exact hu)).resolve_right
    intro h'
    exact hn (isUnit_of_mul_isUnit_left (by simpa using h'.neg : IsUnit ((x 41 + j)*a)))
  exact (reduce_zero _ _).mp ((hc.map (reduce e)).mul_right_eq_zero.mp he)

end Radial

end QS.ActiveClock.Polar
