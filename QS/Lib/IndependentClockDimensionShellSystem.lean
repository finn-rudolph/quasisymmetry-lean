module

public import QS.Lib.IndependentClockDimensionShellRows
public import QS.Lib.IndependentClockDimensionShellControl
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The homogeneous quartic and its vector field in a differential
ring. The Euler term permits any of the five projective charts. -/

@[expose] public section

namespace QS.IndependentClock.Shell

open ActiveClock ActiveClock.Polar MomentField Pole.Formula

variable {K S : Type*} [Field K] [CommRing S] {R : Subring K}
  {e : R} {x : ℕ → K} {D : Derivation ℤ K K} {y : ℕ → R} {π : R →+* S}

structure System (δ : Derivation ℤ S S) (y : ℕ → S) (u : S) : Prop where
  dx : δ (y 4) = y 4^2+u*y 4
  dp : δ (y 5) = y 40*y 5-y 41*y 12+u*y 5
  dt : δ (y 12) = y 40*y 12+y 41*y 5+u*y 12
  da : 2*δ (y 40) = -4*y 40^2+value y radial+2*u*y 40
  db : δ (y 41) = y 42+u*y 41
  ds : 2*δ (y 42) = -8*y 40*y 42+value y angular+4*u*y 42
  row : value y quartic = 0

structure Project (D : Derivation ℤ K K) (e : R) (x : ℕ → K) (y : ℕ → R)
    (π : R →+* S) (δ : Derivation ℤ S S) (u : R) : Prop where
  orbit : Orbit x D
  lift : Lift e x y quadState
  kill : Kill π e y
  num : Numeric S
  du : D e.val = u.val
  deriv : ∀ z w : R, e.val*D z.val = w.val → δ (π z) = π w

namespace Project

variable {δ : Derivation ℤ S S} {u : R} (h : Project D e x y π δ u)
include h

theorem velocity (i) (hi : i ∈ quadState) (w : R) (hw : speed e.val x D i = w.val) :
    δ (π (y i)) = π w + order i*π u*π (y i) := by
  have hh := speed_eq e.val x D i
  rw [← h.lift i hi,hw,h.du] at hh
  have he := h.deriv (y i) (w+order i*u*y i) (by simpa using hh)
  rw [map_add,map_mul,map_mul,map_natCast] at he
  exact he

theorem system : System δ (π ∘ y) (π u) := by
  have ht := equations h.orbit h.lift h.kill h.num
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
      (by rw [speed_x h.orbit]; simp [hc 2,hx,h₁,h₂,hv])
    simpa only [Function.comp_apply,map_add,map_pow,map_mul,h.kill.e,mul_zero,zero_pow (by decide : 2 ≠ 0),
      add_zero,show order 4 = 1 by decide,Nat.cast_one,one_mul] using hz
  · have hz := h.velocity 5 (by decide) (y 40*y 5-y 41*y 12)
      (by rw [speed_p h.orbit]; simp [ha,hp,hb,hv])
    simpa only [Function.comp_apply,map_sub,map_mul,show order 5 = 1 by decide,Nat.cast_one,one_mul] using hz
  · have hz := h.velocity 12 (by decide) (y 40*y 12+y 41*y 5)
      (by rw [speed_y h.orbit]; simp [ha,hp,hb,hv])
    simpa only [Function.comp_apply,map_add,map_mul,show order 12 = 1 by decide,Nat.cast_one,one_mul] using hz
  · have hz := h.velocity 40 (by decide) (-2*y 40^2+y 44)
      (by rw [speed_a h.orbit]; simp [hc 2,ha,hl])
    simp only [map_add,map_mul,map_neg,map_ofNat,map_pow,show order 40 = 1 by decide,
      Nat.cast_one,one_mul] at hz
    rw [← ht.radial]
    simp only [Function.comp_apply,hz]
    ring
  · have hz := h.velocity 41 (by decide) (y 42) ((speed_b h.orbit _).trans hs.symm)
    simpa only [Function.comp_apply,show order 41 = 1 by decide,Nat.cast_one,one_mul] using hz
  have hz := h.velocity 42 (by decide) (-4*y 40*y 42+y 45)
    (by rw [speed_s h.orbit];simp [hc 4,ha,hs,hw])
  simp only [map_add,map_mul,map_neg,map_ofNat,show order 42 = 2 by decide,Nat.cast_ofNat] at hz
  rw [← ht.angular]
  simp only [Function.comp_apply,hz]
  ring

end Project

end QS.IndependentClock.Shell
