module

public import QS.Lib.ClockMixedPoleReduction
public import QS.Lib.ClockMixedJetEight
import QS.Proofs.ClockProfileDirect
import QS.Lib.ClockSylvesterApplication
import Mathlib.Tactic.NormNum

/-!
# Order-six tests for the two mixed profiles

The common calculation in ClockMixedJetEight uses no assumption on
the first oscillator. ClockProfileIdentity identifies the seven rows
used by both the degree bounds and the Sylvester tests.
-/

public section

namespace QS.ClockCurve.Curve.Mixed

namespace Jet

open QS.ClockProfile.Kind (fast_exclusion fast_checked fast_projection fast_agrees
  linear_exclusion linear_checked linear_projection linear_agrees row_eq_cached)

/-- Polynomial projection for the fast profile, both embeddings.
Keep the first amplitude unrestricted, including at the shifted pivot. -/
theorem exclude_fast {g D W E F R c : ℂ} (hg : fastEq g = 0)
    (h : Eight (fast g D W E F c) R) : False :=
  fast_exclusion fast_checked (fast_projection (row_eq_cached fast_agrees.2.2)) hg h

/-- Polynomial projection for the linear profile, both embeddings. -/
theorem exclude_linear {g D W E F R c : ℂ} (hg : linearEq g = 0)
    (h : Eight (linear g D W E F c) R) : False :=
  linear_exclusion linear_checked (linear_projection (row_eq_cached linear_agrees.2.2)) hg h

end Jet

section

variable {s : Scaled} {j : JetData}

/-- Fast pole, no first oscillator. -/
theorem certificate_fast_absent (he : fastEq s.g = 0)
    (hd : s.d₀ = 12*s.Δ+7) (ha : s.A = 0)
    (ht : Scaled.Check s j (-(1/2)) 1 6) : False := by
  clear ha
  obtain ⟨_,h⟩ := Jet.fast_eight he hd ht
  exact Jet.exclude_fast he h

/-- Linear pole, no first oscillator. -/
theorem certificate_linear_absent (he : linearEq s.g = 0)
    (hd : s.d₀ = 8+400/583) (ha : s.A = 0)
    (ht : Scaled.Check s j (20/583) 0 6) : False := by
  clear ha
  obtain ⟨_,h⟩ := Jet.linear_eight he hd ht
  exact Jet.exclude_linear he h

/-- Fast pole, first oscillator present. -/
theorem certificate_fast_present (he : fastEq s.g = 0)
    (hd : s.d₀ = 12*s.Δ+7) (ha : s.A ≠ 0)
    (ht : Scaled.Check s j (-(1/2)) 1 6) : False := by
  clear ha
  obtain ⟨_,h⟩ := Jet.fast_eight he hd ht
  exact Jet.exclude_fast he h

/-- Linear pole, first oscillator present. -/
theorem certificate_linear_present (he : linearEq s.g = 0)
    (hd : s.d₀ = 8+400/583) (ha : s.A ≠ 0)
    (ht : Scaled.Check s j (20/583) 0 6) : False := by
  clear ha
  obtain ⟨_,h⟩ := Jet.linear_eight he hd ht
  exact Jet.exclude_linear he h

end

variable {s : Parameters} {j : JetData}

theorem fast_absent (h : s.Valid) (he : fastEq s.g = 0)
    (hd : s.d₀ = 12*s.Δ+7) (ha : s.amp 1 1 = 0)
    (ht : JetData.Test s j (-(1/2)) 1 6) : False := by
  have hc := Transform.check h (by simp [map_ofNat]) (by simp) ht
  exact certificate_fast_absent (s := s.scale) he (by rw [h.delta_eq]; exact hd) (h.zero_A.mpr ha) hc

theorem linear_absent (h : s.Valid) (he : linearEq s.g = 0)
    (hd : s.d₀ = 8+400/583) (ha : s.amp 1 1 = 0)
    (ht : JetData.Test s j (20/583) 0 6) : False := by
  have hc := Transform.check h (by simp [map_ofNat]) (by simp) ht
  exact certificate_linear_absent (s := s.scale) he hd (h.zero_A.mpr ha) hc

theorem fast_present (h : s.Valid) (he : fastEq s.g = 0)
    (hd : s.d₀ = 12*s.Δ+7) (ha : s.amp 1 1 ≠ 0)
    (ht : JetData.Test s j (-(1/2)) 1 6) : False := by
  have hc := Transform.check h (by simp [map_ofNat]) (by simp) ht
  exact certificate_fast_present (s := s.scale) he (by rw [h.delta_eq]; exact hd) (mt h.zero_A.mp ha) hc

theorem linear_present (h : s.Valid) (he : linearEq s.g = 0)
    (hd : s.d₀ = 8+400/583) (ha : s.amp 1 1 ≠ 0)
    (ht : JetData.Test s j (20/583) 0 6) : False := by
  have hc := Transform.check h (by simp [map_ofNat]) (by simp) ht
  exact certificate_linear_present (s := s.scale) he hd (mt h.zero_A.mp ha) hc

end QS.ClockCurve.Curve.Mixed
