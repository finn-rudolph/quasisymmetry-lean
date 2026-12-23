module

public import QS.Lib.ClockCurveExclusionHarmonic
public import QS.Lib.ClockCurveExclusionExpansion
public import QS.Lib.ClockCurveExclusionReal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Common principal parts of the quadratic functions and the resulting constant sum. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def topK (r L : ℂ) := c (u.g*r^2)*u.z^2 + c (2*u.g*L*r)*u.z
def topG (r L : ℂ) := c (u.g^2*r^2)*u.z^2 + c (4*u.g^2*(L-1)*r)*u.z

def IntegralTop {u : Curve} (v : EndPlace u) (r L : ℂ) :=
  u.scaledK - u.topK r L ∈ v.reg ∧ u.scaledG - u.topG r L ∈ v.reg

def freeSum := u.H (-1) (2/3) + c u.n * u.sinMode 1 1

theorem freeSum_star : laurentConj u.freeSum = u.freeSum := by
  rw [freeSum, map_add, u.H_conj, map_mul, u.cn', sinMode, conj_jet]

theorem sin_formula : u.sinMode 1 1 =
    c (-Complex.I*u.amp 1 1)*u.z + c (Complex.I*conj (u.amp 1 1))*u.z⁻¹ := by
  have hp := u.plus (by decide : 1 ≤ 4) (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  have hm := u.minus (by decide : 1 ≤ 4) (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  simp only [map_mul, map_neg, map_ofNat, pow_one] at hp hm ⊢
  apply mul_left_cancel₀ ActiveClock.two_ne
  linear_combination -c Complex.I*hp + c Complex.I*hm + 2*u.sinMode 1 1*ci_sq

theorem sin_ord : Ordinary u.z (u.sinMode 1 1) := by
  intro v hv
  rw [u.sin_formula]
  exact v.reg.add_mem (v.reg.mul_mem (v.const _) (Or.inr hv.ge))
    (v.reg.mul_mem (v.const _) (v.inv_mem hv.le))

variable {u} {v : EndPlace u} {r L : ℂ}

theorem IntegralTop.principal (h : IntegralTop v r L) (hc : FullAt v r L) (a b : ℝ) :
    u.H a b - u.Principal a b r L ∈ v.reg := by
  have h₀ := v.reg.sub_mem (v.reg.sub_mem h.2 (v.reg.mul_mem (v.const a) h.1))
    (v.reg.mul_mem (v.const b) hc.f_top)
  convert h₀ using 1
  unfold H Principal leadingH nextH topK topG scaledK scaledG scaledF K
  simp only [map_mul, map_sub, map_pow, map_ofNat, map_one]
  ring

theorem Coeff.cancel (hc : u.Coeff r L) (hg : u.g = -1) (hd : u.D₀ = 10/3) :
    u.Principal (-1) (2/3) r L + c u.n*c (-Complex.I*u.amp 1 1)*u.z = 0 := by
  have ha := hc.a
  rw [first, hg, hd] at ha
  have h₁ : u.leadingH (-1) r = 0 := by norm_num [leadingH, hg]
  have h₂ : u.nextH (-1) (2/3) r L + u.n*(-Complex.I*u.amp 1 1) = 0 := by
    rw [nextH, hg, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat]
    linear_combination -Complex.I*ha + 2*r*(L-4/3)*Complex.I_sq
  rw [Principal, h₁, map_zero, zero_mul, zero_add, ← map_mul, ← add_mul, ← map_add, h₂,
    map_zero, zero_mul]

theorem IntegralTop.free (h : IntegralTop v r L) (hc : FullAt v r L)
    (hg : u.g = -1) (hd : u.D₀ = 10/3) : u.freeSum ∈ v.reg := by
  have he := v.reg.add_mem (h.principal hc (-1) (2/3))
    (v.reg.mul_mem (v.const u.n) (v.reg.mul_mem (v.const (Complex.I*conj (u.amp 1 1)))
      (v.inv_mem v.pole.le)))
  convert he using 1
  rw [freeSum, u.sin_formula]
  linear_combination hc.toCoeff.cancel hg hd

theorem NoPole.free_const (h : u.NoPole) (hf : u.FiniteBounds) (h₀ : u.Full)
    (hg : u.g = -1) (ha : ¬ u.present 2 2)
    (hi : ∀ (v : EndPlace u) (r L : ℂ), FullAt v r L → IntegralTop v r L) :
    ∃ a : ℂ, u.freeSum = c a ∧ conj a = a := by
  obtain ⟨_, _, hc⟩ := h₀ (Classical.choice u.infinity)
  obtain ⟨_, _, hd, he⟩ := hc.toCoeff.exceptional hg ha
  have ho := h.clean hf (by
    intro v hv hx
    rcases hx.2.2 with ⟨_,hh,_⟩ | ⟨_,hh,_⟩ <;> norm_num [he] at hh)
  apply u.phase.constant u.freeSum_star
  · intro v hv
    have hr := (hf v hv (h v hv)).1
    exact v.reg.add_mem (v.reg.mul_mem (v.reg.pow_mem (v.const u.n) 2)
      (v.reg.sub_mem (v.reg.sub_mem hr (v.reg.mul_mem (v.const _) (ho.1 v hv)))
        (v.reg.mul_mem (v.const _) (ho.2 v hv))))
      (v.reg.mul_mem (v.const u.n) (u.sin_ord v hv))
  · intro v hv
    obtain ⟨r',L',hc'⟩ := h₀ ⟨v,hv⟩
    exact (hi _ _ _ hc').free hc' hg hd

end

end QS.ClockCurve.Curve
