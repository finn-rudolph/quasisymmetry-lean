module

public import QS.Proofs.ClockCurveExclusionLocal
public import QS.Lib.ClockCurveExclusionIndicial
public import QS.Lib.ClockCurveExclusionIdentify
public import QS.Lib.ClockCurveExclusionMinorRoot
public import QS.Lib.ClockMixedPoleProjection
import QS.Lib.ClockCurveBranchExpand
import QS.Proofs.PressureRows

/-! Principal parts and final tests for the two surviving ordinary rows.
Every remaining ordinary pole is a pole of k above a unit of the phase. -/

public section

namespace QS.ClockCurve.Curve

variable {u : Curve} {r L : ℂ}

theorem FullAt.expand {v : EndPlace u} (hc : FullAt v r L) :
    ∃ t, Expansion v r L t :=
  Branch.expand hc

/-- Indicial step for the principal part. It suffices to reach bounded error. -/
theorem FullAt.integral {v : EndPlace u} (hc : FullAt v r L)
    (hi : NoFraction u.g) : IntegralTop v r L := by
  obtain ⟨t,ht⟩ := hc.expand
  have hn : t ≠ 0 := by
    intro hz
    apply hc.ng
    rw [← ht.spin,hz,zero_pow (by decide : 2 ≠ 0)]
  exact ht.principal hn hc.nr hi

theorem FullAt.nonresonant {v : EndPlace u} (hc : FullAt v r L)
    (hg : u.g ≠ -1/4) : IntegralTop v r L := by
  obtain ⟨t,ht⟩ := hc.expand
  have hn : t ≠ 0 := fun hz => hc.ng (by rw [← ht.spin,hz,zero_pow (by decide : 2 ≠ 0)])
  by_contra hi
  obtain ⟨s,h₁,h₂,hq,hm⟩ := ht.obstructed hn hc.nr hi
  exact hg (minor_root h₁ h₂ hq hm).2

/-- Use only the leading ordinary comparison. One logarithmic end then
supplies all higher coefficients. No ordinary sign or pole count is fixed. -/
theorem Common.mixed_test (h : u.Common r L) (hb : u.present 2 2)
    (v : Place) (hv : v.o u.z = 0) (hk : v.o u.k < 0)
    (hr : Mixed.Root u.g) {a b : ℝ} (hl : u.LaurentH a b r L) :
    ∃ t c j, (Mixed.params u r L t c).Valid ∧
      Mixed.JetData.Test (Mixed.params u r L t c) j a b 6 ∧
      (fastEq u.g = 0 → u.fast) ∧ (linearEq u.g = 0 → u.linear) := by
  have hf : u.Full := fun w => ⟨r,L,h w⟩
  obtain ⟨hB,hC,_,_,hp,_⟩ := u.ordinary_partner hf (Or.inr hb) v hv hk
  obtain ⟨t,hx⟩ := (h (Classical.choice u.infinity)).expand
  obtain ⟨c,hc,heq⟩ := hl
  obtain ⟨j,hj⟩ := hr.test h.coeff hx heq 5
  refine ⟨t,c,j,Mixed.valid hr h.coeff hB hx.spin hc hb,hj,?_,?_⟩
  · intro he
    rcases hp with h₁ | h₂
    · exact h₁.1
    exact (disjoint _ he (linear_eq h.coeff hB hC h₂.1)).elim
  · intro he
    rcases hp with h₁ | h₂
    · exact (disjoint _ (fast_eq h.coeff hB hC h₁.1) he).elim
    exact h₂.1

/-- Fast profile, first oscillator absent. -/
theorem fast_mixed (h : u.Common r L) (ha : ¬ u.present 1 1)
    (hb : u.present 2 2) (v : Place) (hv : v.o u.z = 0) (hk : v.o u.k < 0)
    (he : fastEq u.g = 0) (hl : u.LaurentH (-1/2) 1 r L) : False := by
  obtain ⟨t,c,j,hs,hj,hf,_⟩ := h.mixed_test hb v hv hk (Or.inl he) hl
  norm_num only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_zero] at hj
  exact Mixed.fast_absent hs he (hf he).1 (not_ne_iff.mp (fun h₁ => ha (u.amp11.mp h₁))) hj

/-- Linear profile, first oscillator absent. -/
theorem linear_mixed (h : u.Common r L) (ha : ¬ u.present 1 1)
    (hb : u.present 2 2) (v : Place) (hv : v.o u.z = 0) (hk : v.o u.k < 0)
    (he : linearEq u.g = 0) (hl : u.LaurentH (20/583) 0 r L) : False := by
  obtain ⟨t,c,j,hs,hj,_,hl₁⟩ := h.mixed_test hb v hv hk (Or.inr he) hl
  norm_num only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_zero] at hj
  exact Mixed.linear_absent hs he (hl₁ he).1 (not_ne_iff.mp (fun h₁ => ha (u.amp11.mp h₁))) hj

/-- Fast profile, first oscillator present. -/
theorem fast_first (h : u.Common r L) (ha : u.present 1 1)
    (hb : u.present 2 2) (v : Place) (hv : v.o u.z = 0) (hk : v.o u.k < 0)
    (he : fastEq u.g = 0) (hl : u.LaurentH (-1/2) 1 r L) : False := by
  obtain ⟨t,c,j,hs,hj,hf,_⟩ := h.mixed_test hb v hv hk (Or.inl he) hl
  norm_num only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_zero] at hj
  exact Mixed.fast_present hs he (hf he).1 (u.amp11.mpr ha) hj

/-- Linear profile, first oscillator present. -/
theorem linear_first (h : u.Common r L) (ha : u.present 1 1)
    (hb : u.present 2 2) (v : Place) (hv : v.o u.z = 0) (hk : v.o u.k < 0)
    (he : linearEq u.g = 0) (hl : u.LaurentH (20/583) 0 r L) : False := by
  obtain ⟨t,c,j,hs,hj,_,hl₁⟩ := h.mixed_test hb v hv hk (Or.inr he) hl
  norm_num only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_zero] at hj
  exact Mixed.linear_present hs he (hl₁ he).1 (u.amp11.mpr ha) hj

theorem Full.regular (h : u.Full) : u.NoPole := by
  by_cases ha : u.present 1 1 ∨ u.present 2 2
  · have hp := u.ordinary_partner h ha
    intro v hv
    apply le_of_not_gt
    intro hk
    obtain ⟨hB,hC,a,b,ht,_⟩ := hp v hv hk
    obtain ⟨_,_,hc⟩ := h (Classical.choice u.infinity)
    have hb := ht.quadratic hc.toCoeff hB hC
    obtain ⟨r',L',h₀⟩ := h.common ha (fun _ hn => (hn hb).elim)
    have ho := ordinary_H u.finite_bounds hp ht h₀.coeff hB hC
    have he := ht.root h₀.coeff hB hC
    have hi : NoFraction u.g := he.elim (fun e => fast_indicial e.1) (fun e => linear_indicial e.1)
    have hl := laurent_H ho (fun w => ((h₀ w).integral hi).principal (h₀ w) a b)
    rcases he with ⟨h₁,rfl,rfl⟩ | ⟨h₁,rfl,rfl⟩
    · by_cases h₂ : u.present 1 1
      · exact fast_first h₀ h₂ hb v hv hk h₁ hl
      · exact fast_mixed h₀ h₂ hb v hv hk h₁ hl
    · by_cases h₂ : u.present 1 1
      · exact linear_first h₀ h₂ hb v hv hk h₁ hl
      · exact linear_mixed h₀ h₂ hb v hv hk h₁ hl
  exact u.no_second_regular h (fun h' => ha (.inl h')) (fun h' => ha (.inr h'))

end QS.ClockCurve.Curve
