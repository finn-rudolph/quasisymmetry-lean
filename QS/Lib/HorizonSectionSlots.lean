module

public import QS.Lib.HorizonSectionSound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Coordinates used by the projection. Work over the original ring
with a single lift j of the isotropic sign in both quotients.
Y denotes y/3648 so the four linear shifts have integer coefficients. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber

open Pole.Formula

noncomputable section

variable {R T : Type*} [CommRing R] [CommRing T]

def g (v : R) := 1+v^2

/-- Here 8k = 1. -/
def sign (v k : R) := -v*(1+4*k*g v+3*k*g v^2)

def slots (X : ℕ → R) (j Y : R) : ℕ → R
  | 0 => j
  | 1 => X 40+5-value X (alpha profile)*Y
  | 2 => -j*X 41-45-value X (beta profile)*Y
  | 3 => -j*X 42+2550-value X (gamma profile)*Y
  | 4 => j*X 12-25-value X (theta profile)*Y
  | 5 => X 7
  | 6 => X 8
  | 7 => Y
  | 8 => X 9
  | 9 => X 19
  | 10 => X 2
  | 11 => X 3
  | i => X i

structure Ready (X : ℕ → R) (Y t : R) : Prop where
  k : X 0 = 1
  i : X 1 = 1
  Z : X 43 = 1
  x : X 4 = 25
  u : X 5 = 25*(t+1)
  y : X 6 = 152*Y
  empty₁ : X 10 = 0
  empty₂ : X 11 = 0

variable {X : ℕ → R} {v k j t Y : R}

theorem sign_sq (hk : 8*k = 1) (hg : g v^3 = 0) : sign v k ^ 2 = -1 := by
  have ha : (8*sign v k)^2 = -64 := by
    have hu : 8*sign v k = -v*(8+4*g v+3*g v^2) := by
      unfold sign
      linear_combination -v*(4*g v+3*g v^2)*hk
    rw [hu]
    unfold g at hg ⊢
    linear_combination (9*(1+v^2)^2 + 15*(1+v^2) + 40)*hg
  have he : IsUnit (8:R) := isUnit_iff_exists_inv.mpr ⟨k,hk⟩
  apply (he.pow 2).mul_left_cancel
  linear_combination ha

/-- Express all primary coordinates from the seed. Slots 44–46
will be filled by the three polar equations. -/
theorem Ready.matches (b : Ready X Y t) (π : R →+* T)
    (ht : π t = 0) (hj : π j ^ 2 = -1) :
    Matches π X (π ∘ slots X j Y) := by
  intro i _
  unfold initialForm
  split
  all_goals
    simp only [shift,alpha,beta,gamma,theta,slope,profile,add,value,Function.comp_apply,
      slots,b.k,b.i,b.Z,b.x,b.u,b.y,b.empty₁,b.empty₂,map_add,map_sub,map_mul,map_neg,
      map_ofNat,map_one,map_zero,ht,Int.cast_ofNat,Int.cast_neg,Int.cast_one,
      Int.cast_zero]
  all_goals first
    | ring1
    | linear_combination -(π (X 12))*hj
    | linear_combination -(π (X 41))*hj
    | linear_combination -(π (X 42))*hj

theorem slots_base (π : R →+* T) (h12 : X 12 = 25*v) (hj : π j = -π v)
    (hg : π (g v) = 0) (hy : π Y = 0) (ha : π (X 40+5) = 0)
    (hb : π (X 41+45*v) = 0) (hs : π (X 42-2550*v) = 0)
    (i : ℕ) (hi : i < 4) : π (slots X j Y (i+1)) = 0 := by
  simp only [g,map_add,map_one,map_pow,map_mul,map_ofNat,map_sub] at hg ha hb hs
  have H : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases H with rfl|rfl|rfl|rfl <;>
    simp only [slots,h12,map_sub,map_add,map_mul,map_ofNat,map_neg,hj,hy,mul_zero,sub_zero]
  · exact ha
  · linear_combination π v*hb-45*hg
  · linear_combination π v*hs+2550*hg
  · linear_combination -25*hg

end
end QS.IndependentClock.Horizon.Fiber
