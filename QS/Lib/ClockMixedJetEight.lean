module

public import QS.Lib.ClockMixedJetStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The eight residual polynomials on six free complex inputs.
All state coefficients and the current I are explicit functions of
those inputs. The divisions in step have constant nonzero denominators
on a fixed profile by Regular.nonzero and m ≠ 2 in the tilt solve. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open Polynomial (C X)

noncomputable section

variable {e : Input} {r t : State} {I R : ℂ}

/-- X_tilt starts with 1+2X. R is its free second coefficient. -/
def initial (e : Input) : State :=
  ⟨1+C 2*X,1+C e.D*X,1+C (2-e.D)*X,1+C e.D*X⟩

def second (e : Input) (R : ℂ) := step e 2 R 0 (initial e)

/-- Equivalent to solving M₂/12 with pivot -4. -/
def current (e : Input) (R : ℂ) := ((second e R).mix e 0).coeff 2 / 48

def full (e : Input) (R : ℂ) : State :=
  let I := current e R
  let r₂ := second e R
  let r₃ := step e 3 R I r₂
  let r₄ := step e 4 R I r₃
  let r₅ := step e 5 R I r₄
  step e 6 R I r₅

/-- Multiplication by U² restores the common units of the determinant
calculation. The row denominators are the factors in the packed rows. -/
def Q (e : Input) (R : ℂ) :=
  let t := full e R
  t.U^2*t.quad e (current e R)

def M (e : Input) (R : ℂ) :=
  let t := full e R
  t.U^2*t.mix e (current e R)

/-- Equations for the fast and linear cases in a common order. E is independent. There is no guard
on D, W, E, F, R or c. -/
structure Eight (e : Input) (R : ℂ) : Prop where
  Q3 : (Q e R).coeff 3 / 3 = 0
  M3 : (M e R).coeff 3 / 12 = 0
  M4 : (M e R).coeff 4 / 12 = 0
  H4 : ((full e R).H e).coeff 4 - e.params.top e.a*e.E^2 = 0
  M5 : (M e R).coeff 5 / 12 = 0
  H5 : ((full e R).H e).coeff 5 = 0
  M6 : (M e R).coeff 6 / 12 = 0
  H6 : ((full e R).H e).coeff 6 = 0

def fast (g D W E F c : ℂ) : Input :=
  ⟨g,12*(-1/2-3*g)+7,-(1/2),1,D,W,E,F,c⟩

def linear (g D W E F c : ℂ) : Input :=
  ⟨g,8+400/583,20/583,0,D,W,E,F,c⟩

theorem initial_match (st : Start e r) : Match 2 r (initial e) := by
  have aux {p : Polynomial ℂ} {a : ℂ} (ha : JetData.Starts p 1 a) :
      Agree 2 p (1+C a*X) := by
    refine agree_iff.mpr fun i hi => ?_
    have : i = 0 ∨ i = 1 := by omega
    rw [Polynomial.coeff_add,Polynomial.coeff_one]
    rcases this with rfl|rfl <;> simp [ha.1,ha.2]
  exact ⟨aux st.x,aux st.P,aux st.y,aux st.z⟩

namespace System

variable (s : System e I r) (he : Regular e) (hr : R = r.x.coeff 2)
include s he hr

theorem at_two : Match 3 r (second e R) :=
  s.next he (initial_match s.toStart) (by decide : 2 ≤ 2) (by decide) hr (Or.inl rfl)

theorem current_eq : current e R = I := by
  have hh := ((s.at_two he hr).mix e 0).at_lt (by decide : 2 < 3)
  have hc := (Current.second s.toStart I).2.2
  rw [Polynomial.X_pow_dvd_iff.mp s.mix 2 (by decide),hh] at hc
  unfold current
  linear_combination -hc/48

theorem reconstruction : Match 7 r (full e R) := by
  have hj := s.current_eq he hr
  have h₃ := s.next he (s.at_two he hr) (by decide) (by decide) hr (Or.inr hj)
  have h₄ := s.next he h₃ (by decide) (by decide) hr (Or.inr hj)
  have h₅ := s.next he h₄ (by decide) (by decide) hr (Or.inr hj)
  exact s.next he h₅ (by decide) (by decide) hr (Or.inr hj)

theorem reduced : X^7 ∣ Q e R ∧ X^7 ∣ M e R := by
  have ht := s.reconstruction he hr
  have hq := ht.quad e (current e R)
  have hm := ht.mix e (current e R)
  rw [s.current_eq he hr] at hq hm
  have h₁ := (hq.symm.trans (Agree.zero s.quad)).dv
  have h₂ := (hm.symm.trans (Agree.zero s.mix)).dv
  unfold Q M
  dsimp only
  rw [s.current_eq he hr]
  exact ⟨dvd_mul_of_dvd_right h₁ _, dvd_mul_of_dvd_right h₂ _⟩

theorem eight : Eight e R := by
  obtain ⟨hq,hm⟩ := s.reduced he hr
  rw [Polynomial.X_pow_dvd_iff] at hq hm
  have hh := ((s.reconstruction he hr).H e).symm
  exact ⟨by rw [hq 3 (by decide),zero_div],by rw [hm 3 (by decide),zero_div],
    by rw [hm 4 (by decide),zero_div],sub_eq_zero.mpr ((hh.at_lt (by decide)).trans s.fourth),
    by rw [hm 5 (by decide),zero_div],(hh.at_lt (by decide)).trans s.fifth,
    by rw [hm 6 (by decide),zero_div],(hh.at_lt (by decide)).trans s.sixth⟩

end System

variable {s : Scaled} {j : JetData}

/-- Common entry point for both fast applications. -/
theorem fast_eight (he : fastEq s.g = 0) (hd : s.d₀ = 12*s.Δ+7)
    (ht : Scaled.Check s j (-(1/2)) 1 6) :
    ∃ R, Eight (fast s.g s.L s.W s.E (s.n^4) s.c₁₂) R := by
  obtain ⟨r,h,st⟩ := normalize ht
  have hs := h.system ht st
  have hr : Regular (input s (-(1/2)) 1) := Regular.fast he ht.ng rfl
  have hu : input s (-(1/2)) 1 = fast s.g s.L s.W s.E (s.n^4) s.c₁₂ := by
    unfold input
    rw [hd]
    rfl
  rw [← hu]
  exact ⟨_,hs.eight hr rfl⟩

/-- Common entry point for both linear applications. -/
theorem linear_eight (he : linearEq s.g = 0) (hd : s.d₀ = 8+400/583)
    (ht : Scaled.Check s j (20/583) 0 6) :
    ∃ R, Eight (linear s.g s.L s.W s.E (s.n^4) s.c₁₂) R := by
  obtain ⟨r,h,st⟩ := normalize ht
  have hs := h.system ht st
  have hr : Regular (input s (20/583) 0) := Regular.linear he ht.ng rfl
  have hu : input s (20/583) 0 = linear s.g s.L s.W s.E (s.n^4) s.c₁₂ := by
    unfold input
    rw [hd]
    rfl
  rw [← hu]
  exact ⟨_,hs.eight hr rfl⟩

end
end QS.ClockCurve.Curve.Mixed.Jet
