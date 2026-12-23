module

public import QS.Lib.ClockCurveExclusionDomain
public import QS.Lib.ClockCurveExclusionDescent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Coefficient comparisons at full speed

At a full-speed place take g=t², L=np₁/t and r=−nκ/t. The phase in the polynomial calculation
is then r times the original signed phase. Unlike κ and t, which may change sign together, r
is determined by the harmonics once L is known.
-/

@[expose] public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField ActiveClock
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def Δ : ℂ := (u.d.profiles.b 0 2 : ℂ) - u.d.profiles.b 2 0
def B : ℂ := u.d.profiles.b 1 1
def C₀ : ℂ := (u.d.profiles.b 3 0 : ℂ) - u.d.profiles.b 1 2
def C₂₁ : ℂ := u.d.profiles.b 2 1
def d₀ : ℂ := 2 - 4 * (u.d.profiles.b 2 0 : ℂ) + 2 * u.d.profiles.b 0 2 - u.d.profiles.pp
def g : ℂ := -(u.Δ + 1/2 + Complex.I * u.B) / 3
def D₀ : ℂ := Complex.I * u.B + 2 * u.d.profiles.b 0 2 + u.d.profiles.pp
def W := u.n * (u.d.profiles.I₂ : ℂ)

def first (L : ℂ) := (2*u.g + 1)*L - 2*u.D₀ - 9*u.g - 1

def second := -(2*u.g - 1)*u.D₀ - 6*u.g^2 + 4*u.g

def correction (L : ℂ) :=
  6*(2*u.g-1)*(u.g+1)*L + (45*u.g+9)*u.D₀ + 106*u.g^2 - 34*u.g + 4 -
    36*(u.g+1)*u.W + 18*u.d.profiles.pp

theorem Δ_eq : u.Δ = -1/2 - 3*u.g - Complex.I*u.B := by unfold g; ring

theorem D₀_eq : u.D₀ = Complex.I*u.B + 2 + 4*u.Δ - u.d₀ := by
  unfold D₀ Δ d₀
  ring

theorem n_conj : conj u.n = u.n := Complex.conj_ofReal _

theorem amp11 : u.amp 1 1 ≠ 0 ↔ u.present 1 1 :=
  u.amp_ne (by decide) (by unfold TransportPairs.slot; decide)
theorem amp22 : u.amp 2 2 ≠ 0 ↔ u.present 2 2 :=
  u.amp_ne (by decide) (by unfold TransportPairs.slot; decide)
theorem amp33 : u.amp 3 3 ≠ 0 ↔ u.present 3 3 :=
  u.amp_ne (by decide) (by unfold TransportPairs.slot; decide)

/-- The profile, harmonic and correction equations after eliminating `t` and `κ`. -/
structure Coeff (u : Curve) (r L : ℂ) : Prop where
  ng : u.g ≠ 0
  nr : r ≠ 0
  profile : 6 * (u.C₀ - Complex.I*u.C₂₁) = 58*u.g^2 + 8*u.g + 1
  a : u.n * u.amp 1 1 = -2 * Complex.I * u.g * r * u.first L
  b : 2 * u.n * u.amp 2 2 = Complex.I * u.g * r^2 * u.second
  f : 3 * u.amp 3 3 = -2 * u.g * r * u.amp 2 2
  m : u.correction L = 0

namespace Coeff

variable {u} {r L r' L' : ℂ} (h : Coeff u r L)

include h

theorem first_ne : u.first L ≠ 0 ↔ u.present 1 1 := by
  rw [← u.amp11]
  have hh := congrArg (fun a : ℂ => a ≠ 0) h.a
  simpa [mul_ne_zero_iff, u.nn, h.ng, h.nr, Complex.I_ne_zero] using hh.symm

theorem second_ne : u.second ≠ 0 ↔ u.present 2 2 := by
  rw [← u.amp22]
  have hh := congrArg (fun a : ℂ => a ≠ 0) h.b
  simpa [mul_ne_zero_iff, u.nn, h.ng, h.nr, Complex.I_ne_zero] using hh.symm

theorem paired : u.present 2 2 ↔ u.present 3 3 := by
  rw [← u.amp22, ← u.amp33]
  have hh := congrArg (fun a : ℂ => a ≠ 0) h.f
  simpa [mul_ne_zero_iff, h.ng, h.nr] using hh.symm

theorem second_common (h' : Coeff u r' L') (hb : u.present 2 2) : r = r' := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) h.ng)
    (u.amp22.mpr hb))
  linear_combination -h.f + h'.f

theorem first_common (h' : Coeff u r' L') (ha : u.present 1 1) (he : L = L') : r = r' := by
  subst L'
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) Complex.I_ne_zero) h.ng) (h.first_ne.mpr ha))
  linear_combination -h.a + h'.a

theorem L_common (h' : Coeff u r' L')
    (hex : u.g = -1 → ¬ u.present 2 2 → L = L') : L = L' := by
  have hq : 6*(2*u.g-1)*(u.g+1)*(L-L') = 0 := by
    have h₁ := h.m
    have h₂ := h'.m
    unfold correction at h₁ h₂
    linear_combination h₁ - h₂
  by_cases hn : L = L'
  · exact hn
  have ht := (mul_eq_zero.mp hq).resolve_right (sub_ne_zero.mpr hn)
  have hg : 2*u.g-1 = 0 ∨ u.g = -1 := by
    rcases mul_eq_zero.mp ht with ht | ht
    · exact Or.inl ((mul_eq_zero.mp ht).resolve_left (by norm_num))
    · exact Or.inr (eq_neg_of_add_eq_zero_left ht)
  have hb : u.present 2 2 := by
    rcases hg with h₂ | h₀
    · apply h.second_ne.mp
      rw [second, h₂]
      have he : u.g = 1/2 := by linear_combination h₂/2
      rw [he]
      norm_num
    · exact by_contra fun hnb => hn (hex h₀ hnb)
  have e := h.second_common h' hb
  subst r'
  have he : u.first L = u.first L' :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) Complex.I_ne_zero) h.ng) h.nr) (h.a.symm.trans h'.a)
  have hh : 2*u.g + 1 ≠ 0 := by
    rcases hg with h₂ | h₀
    · intro hz
      have : (1:ℂ) = 0 := by linear_combination (hz - h₂)/2
      exact one_ne_zero this
    · rw [h₀]; norm_num
  apply mul_left_cancel₀ hh
  unfold first at he
  linear_combination he

end Coeff

end

end QS.ClockCurve.Curve
