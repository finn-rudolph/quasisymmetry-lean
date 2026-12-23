module

public import QS.Lib.ClockCurveExclusionCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Laurent polynomial used with ordinary curvature poles

The fast and linear rows have different quadratic requirements and therefore cannot occur
together. Cancel their ordinary principal parts by subtracting a multiple of K and F, then
transfer the common data at infinity to both tails of a Laurent polynomial. Our F is half the
f used in the ordinary-pole tables.
-/

@[expose] public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField ActiveClock
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def H (a b : ℝ) := c u.n^2 * (u.G - c a * u.K - c b * u.F)

def leadingH (a : ℝ) (r : ℂ) := (u.g^2 - a*u.g)*r^2

def nextH (a b : ℝ) (r L : ℂ) :=
  (4*u.g^2*(L-1) - 2*a*u.g*L - 2*b*u.g)*r

def Principal (a b : ℝ) (r L : ℂ) :=
  c (u.leadingH a r)*u.z^2 + c (u.nextH a b r L)*u.z

def LaurentH (a b : ℝ) (r L : ℂ) := ∃ t : ℂ, conj t = t ∧
  u.H a b = c t + u.Principal a b r L + laurentConj (u.Principal a b r L)

def Partner (a b : ℝ) :=
  (u.fast ∧ a = -1/2 ∧ b = 1) ∨ (u.linear ∧ a = 20/583 ∧ b = 0)

def AtPole (v : Place) :=
  u.B = 0 ∧ u.C₂₁ = 0 ∧ ∃ a b : ℝ, u.Partner a b ∧ u.H a b ∈ v.reg

theorem H_conj (a b : ℝ) : laurentConj (u.H a b) = u.H a b := by
  rw [H, map_mul, map_pow, u.cn', map_sub, map_sub, map_mul, map_mul,
    conj_real, conj_real, u.cG, u.cK, u.cF]

variable {u} {r L : ℂ} {a b : ℝ}

theorem Partner.root (h : u.Partner a b) (hc : u.Coeff r L) (hb : u.B = 0) (he : u.C₂₁ = 0) :
    (fastEq u.g = 0 ∧ a = -1/2 ∧ b = 1) ∨
    (linearEq u.g = 0 ∧ a = 20/583 ∧ b = 0) :=
  h.imp (fun e => ⟨fast_eq hc hb he e.1, e.2⟩) (fun e => ⟨linear_eq hc hb he e.1, e.2⟩)

theorem Partner.unique {a' b' : ℝ} (h : u.Partner a b) (h' : u.Partner a' b')
    (hc : u.Coeff r L) (hb : u.B = 0) (he : u.C₂₁ = 0) : a = a' ∧ b = b' := by
  rcases h.root hc hb he with ⟨h₁,rfl,rfl⟩ | ⟨h₁,rfl,rfl⟩ <;>
    rcases h'.root hc hb he with ⟨h₂,rfl,rfl⟩ | ⟨h₂,rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact (disjoint _ h₁ h₂).elim
  · exact (disjoint _ h₂ h₁).elim
  · exact ⟨rfl,rfl⟩

theorem Partner.quadratic (h : u.Partner a b) (hc : u.Coeff r L)
    (hb : u.B = 0) (he : u.C₂₁ = 0) : u.present 2 2 :=
  h.elim (fun e => fast_det hc hb he e.1) (fun e => linear_det hc hb he e.1)

theorem Partner.no_exception (h : u.Partner a b) (hc : u.Coeff r L)
    (hb : u.B = 0) (he : u.C₂₁ = 0) {v : Place} (hv : u.IrregularAt v) : False := by
  rcases h with ⟨ht,_,_⟩ | ⟨ht,_,_⟩
  · have hq := fast_eq hc hb he ht
    have hd := ht.1
    rw [u.Δ_eq, hb, mul_zero] at hd
    unfold fastEq at hq
    rcases hv.2.2 with ⟨_,hd',_⟩ | ⟨_,hd',_⟩ <;>
      rw [show u.g = (1 - u.d₀)/36 by linear_combination hd/36, hd'] at hq <;>
      norm_num at hq
  · have hd := ht.1
    rcases hv.2.2 with ⟨_,hd',_⟩ | ⟨_,hd',_⟩ <;> norm_num [hd'] at hd

theorem ordinary_H (hf : u.FiniteBounds)
    (hp : ∀ v : Place, v.o u.z = 0 → v.o u.k < 0 → u.AtPole v)
    (h : u.Partner a b) (hc : u.Coeff r L) (hb : u.B = 0) (he : u.C₂₁ = 0) :
    Ordinary u.z (u.H a b) := by
  intro v hv
  rcases lt_or_ge (v.o u.k) 0 with hk | hk
  · obtain ⟨_,_,a',b',h',hh⟩ := hp v hv hk
    obtain ⟨rfl,rfl⟩ := h.unique h' hc hb he
    exact hh
  obtain ⟨hg, hF⟩ := hf v hv hk
  have hK : u.K ∈ v.reg := v.reg.pow_mem (Or.inr hk) 2
  exact v.reg.mul_mem (v.reg.pow_mem (v.const _) _)
    (v.reg.sub_mem (v.reg.sub_mem hg (v.reg.mul_mem (v.const _) hK))
      (v.reg.mul_mem (v.const _) (hF.resolve_right (h.no_exception hc hb he))))

theorem laurent_H (ho : Ordinary u.z (u.H a b))
    (hi : ∀ v : EndPlace u, u.H a b - u.Principal a b r L ∈ v.reg) :
    u.LaurentH a b r L := by
  have hm (v : Place) (hv : 0 ≤ v.o u.z) : u.Principal a b r L ∈ v.reg :=
    v.reg.add_mem (v.reg.mul_mem (v.const _) (v.reg.pow_mem (Or.inr hv) _))
      (v.reg.mul_mem (v.const _) (Or.inr hv))
  obtain ⟨t,he,ht⟩ := u.phase.laurent (u.H_conj a b) ho
    (fun v hv => hm v hv.ge) (fun v hv => hm v hv.le) (fun v hv => hi ⟨v,hv⟩)
  exact ⟨t,ht,he⟩

end

end QS.ClockCurve.Curve
