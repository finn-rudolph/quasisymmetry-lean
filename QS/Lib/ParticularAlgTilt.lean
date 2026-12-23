module

public import QS.Lib.ParticularAlgClearance

/-! Independent tilt test. Only the first two rows and Riccati
are needed after both components have become algebraic. -/

public section

namespace QS.ParticularAlg.Tilt

open Cert RowLift Symbols TaylorField LaurentSeries

theorem independent {k n x p T : Germ} {c : ℕ → ℂ}
    (hk : Transcendental ℂ k) (hn : ∃ r : ℂ, r ≠ 0 ∧ n = algebraMap ℂ Germ r)
    (hrk : laurentConj k = k) (hrx : laurentConj x = x)
    (hrp : laurentConj p = p) (hrT : laurentConj T = T)
    (hrc : ∀ i, (c i).im = 0)
    (hg : norm p T ≠ 0) (hp : p ∈ alg k) (ht : T ∈ alg k)
    (hd : derivative ℂ k = k * (p-x))
    (hx : derivative ℂ x = x^2 + W k n T)
    (hq : eval (initial c k n x p T) jet_Q2_0 = 0)
    (hc : eval (initial c k n x p T) angularRow = 0) :
    x ∈ alg k := by
  by_contra h
  have hw : p-x ≠ 0 := sub_ne_zero.mpr fun e => h (e ▸ hp)
  let E := relative (p-x)
  have he : E k = k := by rw [relative_apply, hd, mul_div_cancel_right₀ _ hw]
  obtain ⟨r, hr, hn'⟩ := hn
  have hn₁ : n ∈ alg k := hn'.symm ▸ const_mem k r
  have hm : Motion k n x p T E := by
    refine ⟨fun f => ?_, he, hx, hn₁, hp, ht⟩
    rw [relative_apply, mul_div_cancel₀ _ hw]
  obtain ⟨⟨a, b, h₀⟩, h₂, h₃⟩ := consequences hm h hq hc
  have hw' : laurentConj (p-x) = p-x := by rw [map_sub, hrp, hrx]
  have hj : laurentConj (ang E p T) = ang E p T := by
    rw [ang, map_sub, map_mul, map_mul, relative_real hw' hrp, relative_real hw' hrT, hrp, hrT]
  have hd' : laurentConj (profile c * k^2) = profile c * k^2 := by
    rw [map_mul, profile_real c hrc, map_pow, hrk]
  let slots := splitEuler he (profile_deriv E c) rfl hd' hj (relative_real hw' hj) h₂ h₃
  obtain ⟨V, hv, hkv⟩ := over_zero hk
  have o : Origin k E V.valuation :=
    ⟨hk.ne_zero, he, relative_constants hw, hv, hkv⟩
  have hn₂ : V.valuation n = 1 := by rw [hn']; exact Spectrum.val_const _ hv hr
  obtain ⟨L⟩ := slots.leading o hg
  exact Leading.incompatible o rfl rfl rfl hp ht (clearance o hn₂ h₀ h₂) L

end QS.ParticularAlg.Tilt
