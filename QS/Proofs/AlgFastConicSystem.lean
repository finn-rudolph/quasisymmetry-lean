module

public import QS.Proofs.AlgFastConicScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The normalized flow and its homogeneous part for an arbitrary
weight-one pivot. Adapted from `IndependentClockDimensionShellFlow`
and `IndependentClockDimensionShellSystem`. The extra slots are constant. -/

@[expose] public section

namespace QS.Conic20

open ActiveClock ActiveClock.Polar ActiveClock.Packed IndependentClock IndependentClock.Shell

noncomputable section

variable {K S : Type*} [Field K] [CommRing S] {R : Subring K}
  {x : ℕ → K} {D : Derivation ℤ K K}

namespace Orbit20
section

variable (h : Orbit20 x D) (e : K)

include h

theorem speed_x : speed e x D 4 = point e x 4^2+2*point e x 1^2*point e x 2*point e x 12*e+
    (-point e x 1^4*point e x 2^2+point e x 2^2)*e^2 := by
  simp [speed,point,order,Pole.up,grade,h.model.d_x]
  ring

theorem speed_p : speed e x D 5 = point e x 40*point e x 5-point e x 41*point e x 12 := by
  simp [speed,point,order,Pole.up,grade,h.dp]
  ring

theorem speed_y : speed e x D 12 = point e x 40*point e x 12+point e x 41*point e x 5 := by
  simp [speed,point,order,Pole.up,grade,h.dy]
  ring

theorem speed_a : speed e x D 40 = -2*point e x 40^2+point e x 44 := by
  simp [speed,point,order,Pole.up,grade,h.da]
  ring

theorem speed_b : speed e x D 41 = point e x 42 := by
  rw [speed,h.dw];rfl

theorem speed_s : speed e x D 42 = -4*point e x 40*point e x 42+point e x 45 := by
  simp [speed,point,order,Pole.up,grade,h.dh]
  ring

theorem speed_z : e*D (x 43) = x 43*(-2*point e x 40) := by
  simp [point,order,Pole.up,grade,h.dz]
  ring

variable {e} {R : Subring K} (hr : Contains R (point e x) quad) (he : e ∈ R)

include hr he

theorem speed_mem (j : ℕ) (hj : j ∈ ratesState) : speed e x D j ∈ R := by
  have hp (i) (hi : i ∈ quad) := hr i hi
  have h₁ := hp 1 (by decide)
  have h₂ := hp 2 (by decide)
  have hx := hp 4 (by decide)
  have hu := hp 5 (by decide)
  have hv := hp 12 (by decide)
  have ha := hp 40 (by decide)
  have hb := hp 41 (by decide)
  have hs := hp 42 (by decide)
  have hl := hp 44 (by decide)
  have hw := hp 45 (by decide)
  have hall : ∀ j ∈ ratesState, j = 4 ∨ j = 5 ∨ j = 12 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨
      j = 0 ∨ j = 1 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 43 ∨ j ∈ RowLift.consts := by
    decide +kernel
  rcases hall j hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
  · rw [speed_x h]
    repeat' first | assumption | apply R.add_mem | apply R.mul_mem | apply R.neg_mem |
      apply ofNat_mem | apply pow_mem
  · rw [speed_p h]; exact R.sub_mem (R.mul_mem ha hu) (R.mul_mem hb hv)
  · rw [speed_y h]; exact R.add_mem (R.mul_mem ha hv) (R.mul_mem hb hu)
  · rw [speed_a h]
    exact R.add_mem (R.mul_mem (R.neg_mem (ofNat_mem R 2)) (pow_mem ha _)) hl
  · rw [speed_b h]; exact hs
  · rw [speed_s h]
    exact R.add_mem (R.mul_mem (R.mul_mem (R.neg_mem (ofNat_mem R 4)) ha) hs) hw
  · have hk := hp 0 (by decide)
    rw [show speed e x D 0 = -point e x 0*point e x 4+point e x 0*point e x 5 by
      simp [speed,point,order,Pole.up,grade,h.model.d_k];ring]
    exact R.add_mem (R.mul_mem (R.neg_mem hk) hx) (R.mul_mem hk hu)
  · rw [show speed e x D 1 = point e x 1*point e x 4-point e x 1*point e x 5 by
      simp [speed,point,order,Pole.up,grade,h.model.d_ki];ring]
    exact R.sub_mem (R.mul_mem h₁ hx) (R.mul_mem h₁ hu)
  · rw [speed,h.model.d_a]
    apply R.mul_mem (pow_mem he _)
    simpa [point,order,Pole.up,grade] using R.mul_mem (R.neg_mem h₂) (hp 20 (by decide))
  · rw [speed,h.model.d_b]
    apply R.mul_mem (pow_mem he _)
    simpa [point,order,Pole.up,grade] using R.mul_mem h₂ (hp 19 (by decide))
  · rw [speed,h.model.d_c]
    apply R.mul_mem (pow_mem he _)
    simpa [point,order,Pole.up,grade] using
      R.mul_mem (R.mul_mem (R.neg_mem (ofNat_mem R 2)) h₂) (hp 22 (by decide))
  · rw [speed,h.model.d_d]
    apply R.mul_mem (pow_mem he _)
    simpa [point,order,Pole.up,grade] using
      R.mul_mem (R.mul_mem (ofNat_mem R 2) h₂) (hp 21 (by decide))
  · rw [speed,show order 43 = 0 by decide,zero_add,pow_one,speed_z h]
    have hz : x 43 ∈ R := by simpa [point,order,Pole.up,grade] using hp 43 (by decide)
    exact R.mul_mem hz (R.mul_mem (R.neg_mem (ofNat_mem R 2)) ha)
  rw [speed,h.model.consts_ok j hc,mul_zero]; exact R.zero_mem


end
end Orbit20

variable {e : R} {y : ℕ → R} {π : R →+* S}

structure Project (D : Derivation ℤ K K) (e : R) (x : ℕ → K) (y : ℕ → R)
    (π : R →+* S) (δ : Derivation ℤ S S) (u : R) : Prop where
  orbit : Orbit20 x D
  lift : Lift e x y quad
  kill : Kill π e y
  num : Numeric S
  du : D e.val = u.val
  deriv : ∀ z w : R, e.val*D z.val = w.val → δ (π z) = π w

namespace Project

variable {δ : Derivation ℤ S S} {u : R} (h : Project D e x y π δ u)
include h

theorem velocity (i) (hi : i ∈ quad) (w : R) (hw : speed e.val x D i = w.val) :
    δ (π (y i)) = π w + order i*π u*π (y i) := by
  have hh := speed_eq e.val x D i
  rw [← h.lift i hi,hw,h.du] at hh
  have he := h.deriv (y i) (w+order i*u*y i) (by simpa using hh)
  rw [map_add,map_mul,map_mul,map_natCast] at he
  exact he

theorem system : System δ (π ∘ y) (π u) := by
  have ht := h.orbit.identities.equations h.lift h.kill h.num
  have h₁ := h.lift 1 (by decide)
  have h₂ := h.lift 2 (by decide)
  have hx := h.lift 4 (by decide)
  have hp := h.lift 5 (by decide)
  have hv := h.lift 12 (by decide)
  have ha := h.lift 40 (by decide)
  have hb := h.lift 41 (by decide)
  have hs := h.lift 42 (by decide)
  have hl := h.lift 44 (by decide)
  have hw := h.lift 45 (by decide)
  have hc (m : ℕ) [m.AtLeastTwo] : (OfNat.ofNat m:R).val = (OfNat.ofNat m:K) :=
    map_ofNat R.subtype m
  refine ⟨?_,?_,?_,?_,?_,?_,ht.quartic⟩
  · have hz := h.velocity 4 (by decide) (y 4^2+2*y 1^2*y 2*y 12*e+(-y 1^4*y 2^2+y 2^2)*e^2)
      (by rw [h.orbit.speed_x]; simp [hc 2,hx,h₁,h₂,hv])
    simpa only [Function.comp_apply,map_add,map_pow,map_mul,h.kill.e,mul_zero,zero_pow (by decide : 2 ≠ 0),
      add_zero,show order 4 = 1 by decide,Nat.cast_one,one_mul] using hz
  · have hz := h.velocity 5 (by decide) (y 40*y 5-y 41*y 12)
      (by rw [h.orbit.speed_p]; simp [ha,hp,hb,hv])
    simpa only [Function.comp_apply,map_sub,map_mul,show order 5 = 1 by decide,Nat.cast_one,one_mul] using hz
  · have hz := h.velocity 12 (by decide) (y 40*y 12+y 41*y 5)
      (by rw [h.orbit.speed_y]; simp [ha,hp,hb,hv])
    simpa only [Function.comp_apply,map_add,map_mul,show order 12 = 1 by decide,Nat.cast_one,one_mul] using hz
  · have hz := h.velocity 40 (by decide) (-2*y 40^2+y 44)
      (by rw [h.orbit.speed_a]; simp [hc 2,ha,hl])
    simp only [map_add,map_mul,map_neg,map_ofNat,map_pow,show order 40 = 1 by decide,
      Nat.cast_one,one_mul] at hz
    rw [← ht.radial]
    simp only [Function.comp_apply,hz]
    ring
  · have hz := h.velocity 41 (by decide) (y 42) ((h.orbit.speed_b _).trans hs.symm)
    simpa only [Function.comp_apply,show order 41 = 1 by decide,Nat.cast_one,one_mul] using hz
  have hz := h.velocity 42 (by decide) (-4*y 40*y 42+y 45)
    (by rw [h.orbit.speed_s];simp [hc 4,ha,hs,hw])
  simp only [map_add,map_mul,map_neg,map_ofNat,show order 42 = 2 by decide,Nat.cast_ofNat] at hz
  rw [← ht.angular]
  simp only [Function.comp_apply,hz]
  ring


end Project

end

end QS.Conic20
