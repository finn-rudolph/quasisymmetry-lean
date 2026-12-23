module

public import QS.Lib.ClockCurveExclusionWaveRates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! O, nonreal case. Take the skew and constant parts of the
first lift before substituting in Q and C. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def theta := u.D₀+3*u.g
def ratio (L : ℂ) := u.S L/(u.g*conj u.g)
def A₁ (D S g : ℂ) := -2*(-g^2+(2*S-2*D)*g+S)
def A₂ (D g : ℂ) := -g*((2*g-1)*D-g)/2

theorem theta_real : conj u.theta = u.theta := by
  rw [theta,map_add,map_mul,map_ofNat,u.star_D,u.star_g]
  ring

theorem W_real : conj u.W = u.W := by
  rw [W,map_mul,u.n_conj,Complex.conj_ofReal]

theorem b02_eq : 2*(u.d.profiles.b 0 2 : ℂ) =
    u.theta - 3*(u.g+conj u.g)/2-u.d.profiles.pp := by
  unfold theta D₀
  linear_combination u.star_g/2

theorem B_eq : Complex.I*u.B = -3*(u.g-conj u.g)/2 := by
  linear_combination -u.star_g/2

theorem A₁_eq (L : ℂ) : A₁ u.theta (u.S L) u.g = -2*u.g*u.first L := by
  unfold theta S A₁ first
  ring

theorem A₂_eq : A₂ u.theta u.g = u.g*u.second/2 := by
  unfold theta A₂ second
  ring

def pencil (D S R W p g t : ℂ) :=
  -17*g^2-55*g-2+(12*g+6)*S-6*R*t+(45*g+9)*D-36*(g+1)*W+18*p

namespace Chart

variable {u} {r L : ℂ} (h : u.Chart r L)
include h

theorem ratio_real : conj (u.ratio L) = u.ratio L := by
  rw [ratio,map_div₀,map_mul (starRingEnd ℂ),h.real_S,show conj (conj u.g) = u.g from star_star _,mul_comm]

theorem ratio_eq : u.ratio L*conj u.g = L-1 := by
  have hg := h.ng
  have ht := (map_ne_zero (starRingEnd ℂ)).mpr h.ng
  rw [ratio,S]
  field_simp

theorem pencil_eq : pencil u.theta (u.S L) (u.ratio L) u.W u.d.profiles.pp u.g (conj u.g) = 0 := by
  have hm := h.m
  unfold correction at hm
  rw [pencil, mul_assoc 6 (u.ratio L),h.ratio_eq,S,theta]
  linear_combination hm

theorem eq_W (hg : conj u.g ≠ u.g) :
    36*u.W = -17*(u.g+conj u.g)-55+12*u.S L+45*u.theta+6*u.ratio L := by
  have hp := h.pencil_eq
  have ht := congrArg (starRingEnd ℂ) hp
  unfold pencil at hp ht
  simp only [map_sub,map_add,map_mul,map_pow,map_neg,map_one,map_ofNat,map_zero,u.theta_real,
    h.real_S,h.ratio_real,u.W_real,Complex.conj_ofReal,show conj (conj u.g) = u.g from star_star _] at ht
  apply mul_left_cancel₀ (sub_ne_zero.mpr hg)
  linear_combination hp - ht

theorem eq_pp (hg : conj u.g ≠ u.g) :
    18*(u.d.profiles.pp : ℂ) = -17*u.g*conj u.g+2-6*u.S L-9*u.theta+
      36*u.W+6*u.ratio L*(u.g+conj u.g) := by
  have hp := h.pencil_eq
  unfold pencil at hp
  linear_combination hp + u.g*h.eq_W hg

theorem one_angular :
    c u.n*u.cosMode 1 1 = c Complex.I*(c (A₁ u.theta (u.S L) u.g)*u.phaseAt r -
      c (A₁ u.theta (u.S L) (conj u.g))*laurentConj (u.phaseAt r)) ∧
    c u.n*u.sinMode 1 1 = c (A₁ u.theta (u.S L) u.g)*u.phaseAt r +
      c (A₁ u.theta (u.S L) (conj u.g))*laurentConj (u.phaseAt r) := by
  have he := u.phase_pair (r := r) (b := A₁ u.theta (u.S L) u.g) (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
    (by rw [u.A₁_eq]; linear_combination h.a)
  simpa only [A₁,pow_one,map_mul (starRingEnd ℂ),map_neg (starRingEnd ℂ),map_pow (starRingEnd ℂ),
    map_add (starRingEnd ℂ),map_sub (starRingEnd ℂ),map_ofNat (starRingEnd ℂ),u.theta_real,h.real_S] using he

theorem two_angular :
    c u.n*u.cosMode 2 2 = c Complex.I*(c (A₂ u.theta u.g)*u.phaseAt r^2 -
      c (A₂ u.theta (conj u.g))*laurentConj (u.phaseAt r)^2) ∧
    c u.n*u.sinMode 2 2 = c (A₂ u.theta u.g)*u.phaseAt r^2 +
      c (A₂ u.theta (conj u.g))*laurentConj (u.phaseAt r)^2 := by
  have he := u.phase_pair (r := r) (b := A₂ u.theta u.g) (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)
    (by rw [u.A₂_eq]; linear_combination h.b/2)
  simpa only [A₂,map_mul (starRingEnd ℂ),map_neg (starRingEnd ℂ),map_div₀ (starRingEnd ℂ),
    map_sub (starRingEnd ℂ),map_ofNat (starRingEnd ℂ),map_one (starRingEnd ℂ),u.theta_real] using he

end Chart

end

end QS.ClockCurve.Curve
