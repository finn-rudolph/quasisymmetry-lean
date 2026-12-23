module

public import QS.Lib.ClockEndBalanceFast
public import QS.Lib.ClockEndBalanceCoupledAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# One degree lower at a divergent pole

Write the two residual equations in the same units, multiplying the
second by −3/J. The direct inputs from harmonics 1 and 3 have different
ratios. Only the index-three term on the positive branch can cancel a
nonzero residual.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates

noncomputable section

def Edge (r s : ℚ) (d : ℂ) :=
  ∃ l m : ℂ, (l ≠ 0 → 4*r = 1) ∧ (m ≠ 0 → 4*r = 3) ∧
    d+l+m = 0 ∧ d+3*s*l+s*m = 0

theorem Edge.reduce {r s : ℚ} {d : ℂ} (h : Edge r s d) (hs : s = 1 ∨ s = -1) :
    d = 0 ∨ r*s = 3/4 := by
  obtain ⟨l,m,hl,hm,h₁,h₂⟩ := h
  by_cases h : l = 0
  · subst l
    by_cases e : m = 0
    · left
      simpa [e] using h₁
    rcases hs with hs|hs
    · right
      rw [hs]
      linarith [hm e]
    · left
      rw [hs,Rat.cast_neg,Rat.cast_one] at h₂
      linear_combination (h₁+h₂)/2
  have e : m = 0 := by by_contra e; linarith [hl h,hm e]
  subst m
  left
  rcases hs with hs|hs
  · rw [hs,Rat.cast_one] at h₂
    linear_combination (3*h₁-h₂)/2
  · rw [hs,Rat.cast_neg,Rat.cast_one] at h₂
    linear_combination (3*h₁+h₂)/4

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b : ℂ}

namespace Fast

variable (h : Fast w s t a b)
include h

theorem coupled : Coupled.Data w s t a b :=
  ⟨h.sign,h.spin,h.pair,h.eqs.negative⟩

/-- The second direct row is only needed at the three matches where the ratio of the direct terms
is incompatible with the ratio of the remainders. Measure C₄₂ in units of n³. -/
theorem direct_raw (ha : a = 0) (hb : b = 0)
    (he : 9*(w.index u.k:ℂ)*s + 2*t^2 - 4 = 0) {l m : ℂ}
    (hv : Coupled.Result w s t a b l m)
    (hm : 4*w.index u.k = 1 ∨ (4*w.index u.k = 3 ∧ s = -1)) :
    4*(t^2+1)*(32*t^2-1)*(2*t^2+5)^2/3645 + l/5 - 9*m/5 = 0 := by
  have hp : ¬u.present 1 1 ∧ ¬u.present 2 2 := by
    rcases hm with hr|⟨hr,rfl⟩
    · have hg := h.pair.hb.regular
      rw [K,← pow_succ] at hg
      exact ⟨w.forbidden h.sign.hk (d := 2) (by decide : 1 ≤ 4)
        (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) h.pair.ha.regular
          (by norm_num; linarith),
        w.forbidden h.sign.hk (d := 3) (by decide : 2 ≤ 4)
          (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) hg (by norm_num; linarith)⟩
    exact h.coupled.negative_absent h.nt (by linarith)
  have h₁ := h.pair.ha
  rw [ha,mul_zero,mul_zero] at h₁
  have ht := third_projection_raw h.sign hm (Or.inr ⟨hp.1,t,h.nt,h.spin⟩) h₁ hp.2 hv.one hv.three
  have hh := hv.eq
  rw [ha,hb,Coupled.unmatched h.sign.sign he] at hh
  rcases h.sign.sign with hs|hs
  · rw [hs,Rat.cast_one] at ht hh
    linear_combination ht/5-hh/120
  rw [hs,Rat.cast_neg,Rat.cast_one] at ht hh
  linear_combination ht/5+hh/120

variable (hc : Coupled.test = true)
include hc

theorem first_raw (hs : s = 1) (hr : w.index u.k = 1/2) (ha : a ≠ 0)
    (he : a = 2*t^2+1/2) : -3*u.n^3/20 = 0 := by
  have hb : b = 0 := by by_contra hn; linarith [h.pair.mb hn]
  obtain ⟨l,m,hv⟩ := h.coupled.result hc (h.coupled.positive_waves hs (by linarith))
  have hh := hv.no_match (by linarith) (by linarith)
  rw [hr,hs,he,hb] at hh
  push_cast at hh
  rw [Coupled.half] at hh
  norm_num at hh

theorem second_raw (hs : s = 1) (hr : w.index u.k = 2/3) (ha : a = 0) (hb : b ≠ 0)
    (he : 3*b = t*(t^2+1)) :
    4*u.n^3*(t^2+1)*(6*t^2+1)/135 = 0 := by
  obtain ⟨l,m,hv⟩ := h.coupled.result hc (h.coupled.positive_waves hs (by linarith))
  have hh := hv.no_match (by linarith) (by linarith)
  rw [hr,hs,ha] at hh
  push_cast at hh
  rw [Coupled.two he] at hh
  linear_combination -u.n^3*hh/120

theorem unmatched_raw (ha : a = 0) (hb : b = 0) (he : 9*(w.index u.k:ℂ)*s + 2*t^2 - 4 = 0) :
    (w.index u.k*s = -1 ∧ (u.present 1 1 ∨ u.present 2 2)) ∨
    Edge (w.index u.k) s (4*u.n^3*(t^2+1)*(32*t^2-1)*(2*t^2+5)^2/3645) := by
  by_cases hx : w.index u.k*s = -1 ∧ (u.present 1 1 ∨ u.present 2 2)
  · exact Or.inl hx
  obtain ⟨l,m,hv⟩ := h.coupled.result hc (h.coupled.waves (fun _ => h.nt) (fun hr hp => hx ⟨hr,hp⟩))
  have hh := hv.eq
  rw [ha,hb,Coupled.unmatched h.sign.sign he] at hh
  right
  refine ⟨u.n^3*l/5,-9*u.n^3*m/5,fun hn => hv.ml ?_,fun hn => hv.mm ?_,?_,?_⟩
  · intro hz; simp [hz] at hn
  · intro hz; simp [hz] at hn
  · by_cases hm : 4*w.index u.k = 1 ∨ (4*w.index u.k = 3 ∧ s = -1)
    · linear_combination u.n^3*h.direct_raw ha hb he hv hm
    have hl : l = 0 := by by_contra hn; exact hm (Or.inl (hv.ml hn))
    rw [hl] at hh ⊢
    rcases h.sign.sign with hs|hs
    · rw [hs,Rat.cast_one] at hh
      linear_combination -u.n^3*hh/120
    have hm' : m = 0 := by by_contra hn; exact hm (Or.inr ⟨hv.mm hn,hs⟩)
    rw [hm',hs,Rat.cast_neg,Rat.cast_one] at hh
    rw [hm']
    linear_combination u.n^3*hh/120
  · rcases h.sign.sign with hs|hs
    · rw [hs,Rat.cast_one] at hh ⊢
      linear_combination -u.n^3*hh/120
    · rw [hs,Rat.cast_neg,Rat.cast_one] at hh ⊢
      linear_combination u.n^3*hh/120

theorem no_first : a = 0 := by
  by_contra ha
  have hr : w.index u.k = 1/2 := by linarith [h.pair.ma ha]
  have hs := h.sign.sign.resolve_right (fun e => ha (h.eqs.negative e).1)
  have hb : b = 0 := by by_contra e; linarith [h.pair.mb e]
  have hcol := h.eqs.c
  rw [column,hr,hs,hb,mul_zero,sub_zero] at hcol
  have he := (mul_eq_zero.mp hcol).resolve_left h.nt
  push_cast at he
  have hf : a = 2*t^2+1/2 := by linear_combination -2*he
  exact (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 u.nn)) (by norm_num))
    (h.first_raw hc hs hr ha hf)

theorem matched_second (hb : b ≠ 0) : s = 1 ∧ w.index u.k = 2/3 ∧ t^2 = -1/6 := by
  obtain ⟨hs,hr,he⟩ := h.eqs.fast_matched hb rfl rfl
  have hm := h.second_raw hc hs hr (h.no_first hc) hb he
  have ht : t^2+1 ≠ 0 := by
    intro ht
    rw [ht,mul_zero] at he
    exact hb ((mul_eq_zero.mp he).resolve_left (by norm_num))
  have hp := (div_eq_zero_iff.mp hm).resolve_right (by norm_num)
  have hq := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 3 u.nn)) ht)
  exact ⟨hs,hr,by linear_combination hq/6⟩

theorem table (hb : b = 0) (hr : w.index u.k*s ≠ 1) :
    (w.index u.k*s = -1 ∧ t^2 = 13/2 ∧ (u.present 1 1 ∨ u.present 2 2)) ∨
    (w.index u.k*s = 3/4 ∧ t^2 = -11/8) ∨
    (w.index u.k*s = 2/3 ∧ t^2 = -1) ∨
    (w.index u.k*s = 7/16 ∧ t^2 = 1/32) := by
  have ha := h.no_first hc
  have he := h.mismatch hr ha hb
  have hcast : 9*((w.index u.k*s:ℚ):ℂ)+2*t^2-4 = 0 := by rw [Rat.cast_mul,← mul_assoc]; exact he
  rcases h.unmatched_raw hc ha hb he with ⟨h₁,h₂⟩|h₃
  · rw [h₁] at hcast
    push_cast at hcast
    exact Or.inl ⟨h₁,by linear_combination hcast/2,h₂⟩
  right
  rcases h₃.reduce h.sign.sign with hv|h₁
  swap
  · rw [h₁] at hcast
    push_cast at hcast
    exact Or.inl ⟨h₁,by linear_combination hcast/2⟩
  right
  have ht : 2*t^2+5 ≠ 0 := by
    intro hx
    apply hr
    have hy : ((w.index u.k*s:ℚ):ℂ) = 1 := by linear_combination (hcast-hx)/9
    exact_mod_cast hy
  have hm := (mul_eq_zero.mp ((div_eq_zero_iff.mp hv).resolve_right (by norm_num))).resolve_right
    (pow_ne_zero 2 ht)
  rcases mul_eq_zero.mp hm with ha'|hb'
  · have hu := (mul_eq_zero.mp ha').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 u.nn))
    have hf : ((w.index u.k*s:ℚ):ℂ) = ((2/3:ℚ):ℂ) := by
      push_cast
      linear_combination (he-2*hu)/9
    exact Or.inl ⟨Rat.cast_injective hf,by linear_combination hu⟩
  have hf : ((w.index u.k*s:ℚ):ℂ) = ((7/16:ℚ):ℂ) := by
    push_cast
    linear_combination he/9-hb'/144
  exact Or.inr ⟨Rat.cast_injective hf,by linear_combination hb'/32⟩

end Fast

end

end QS.ClockCurve.Curve.Rates
