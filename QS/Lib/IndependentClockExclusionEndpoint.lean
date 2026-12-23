module

public import QS.Lib.IndependentClockExclusionSpeeds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Final scalar tests at full speed. We keep the moving and fixed
tilt comparisons separate. -/

@[expose] public section

namespace QS.ClockExclusion.Corner

noncomputable section

variable {n T d A B v y : ℂ}

structure Moving (g d : ℂ) : Prop where
  minus : g = -1 → 27/2-5*d/4 = 0 ∧ 21*d-234 = 0
  half : g = 1/2 → 14*d+69 = 0 ∧ -(12*d+59)/5 = 0
  thirds : g = -2/3 → 2*(567*d-4016)/243 = 0 ∧ -2*(1377*d-9832)/3645 = 0

theorem Moving.impossible {g : ℂ} (h : Moving g d)
    (hg : g = -1 ∨ g = 1/2 ∨ g = -2/3) : False := by
  rcases hg with he|he|he
  · obtain ⟨a,b⟩ := h.minus he
    have hd : d = 54/5 := by linear_combination -4/5*a
    rw [hd] at b
    norm_num at b
  · obtain ⟨a,b⟩ := h.half he
    have hd : d = -69/14 := by linear_combination a/14
    rw [hd] at b
    norm_num at b
  obtain ⟨a,b⟩ := h.thirds he
  have hd : d = 4016/567 := by linear_combination 243/(2*567)*a
  rw [hd] at b
  norm_num at b

/-- On the surface, the rate-one comparison and the opposite
polarization comparison at rate two. t² is read at Z⁰ first. -/
structure Opposite (n T d A : ℂ) : Prop where
  half : T^2 = 1/2 → -1/(8*n) = 0
  minus : T^2 = -1 → (3*d-26)/(4*n) = 0
  rate_two : T^2 = -1 → d = 26/3 → ∃ x₀ : ℂ, (54-5*d)*x₀/4 = 0 ∧
    (x₀ = 0 → ∃ x₁ : ℂ, (54-5*d)*x₁/4 = 0 ∧ (21*d-234)*x₁+2*n*T*A = 0)

theorem Opposite.impossible (h : Opposite n T d A) (hn : n ≠ 0) (ha : A ≠ 0)
    (hg : T^2 = -1 ∨ T^2 = 1/2) : False := by
  rcases hg with hg|hg
  · have he := h.minus hg
    field_simp at he
    have hd : d = 26/3 := by linear_combination he/3
    obtain ⟨x₀,h₀,hx⟩ := h.rate_two hg hd
    have hz (x : ℂ) (h : (54-5*d)*x/4 = 0) : x = 0 := by
      rw [hd] at h
      linear_combination (3/8)*h
    obtain ⟨x₁,h₁,h₂⟩ := hx (hz x₀ h₀)
    rw [hz x₁ h₁,mul_zero,zero_add] at h₂
    have ht : T ≠ 0 := by intro h; rw [h] at hg; norm_num at hg
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hn) ht) ha h₂
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hn) (h.half hg)

/-- After the transversal rate-two Riccati comparison the response
in C is three times T times the response in Q, but there is a source
in C alone. -/
structure FixedSecond (T B : ℂ) : Prop where
  variation : ∃ U : ℂ, -4*(2*T^2+1)/3*U = 0 ∧ -4*T*(2*T^2+1)*U-B/2 = 0

theorem FixedSecond.impossible (h : FixedSecond T B) (hb : B ≠ 0) : False := by
  obtain ⟨u,hq,hc⟩ := h.variation
  apply hb
  linear_combination 6*T*hq-2*hc

/-- Weight zero, at half speed. v is the spin coefficient at Z³t
and y the subsequent tilt coefficient at Z⁴t². -/
structure HalfZero (n B v y : ℂ) : Prop where
  spin : -v/4-B/2 = 0
  tilt : n*y = v
  next : 2*v^2-3*n*B*y-8*B*v = 0

theorem HalfZero.impossible (h : HalfZero n B v y) (hb : B ≠ 0) : False := by
  have he : v = -2*B := by linear_combination -4*h.spin
  have ht : 30*B^2 = 0 := by
    have hh := h.next
    rw [show 3*n*B*y = 3*B*v by rw [← h.tilt]; ring,he] at hh
    linear_combination hh
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hb) ht

/-- Full speed with zero spin. At t² log², the Z³ part of the
linear log coefficient v gives the Z⁴ tilt y. The final equation
is the Z⁶ coefficient, keeping the quadratic polarization term. -/
structure FullZero (n B v y : ℂ) : Prop where
  spin : v = -2*B
  tilt : n*y = -v
  next : -4*v^2-2*n*B*y = 0

theorem FullZero.impossible (h : FullZero n B v y) (hb : B ≠ 0) : False := by
  have ht : -20*B^2 = 0 := by
    have hh := h.next
    rw [show 2*n*B*y = 2*B*(-v) by rw [← h.tilt]; ring,h.spin] at hh
    linear_combination hh
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hb) ht

end
end QS.ClockExclusion.Corner
