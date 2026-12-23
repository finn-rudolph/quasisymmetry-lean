module

public import QS.Proofs.ParticularAlgNorm
public import QS.Proofs.AlgSignedLimitSpeed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Return to the sign convention of Signed.End after obtaining
4EG+2k² = 0. In this case w=0 witnesses the endpoint. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Tilt Speed Signed

theorem reverse {k G u : Germ} (hk : Transcendental ℂ k) (hu : u ≠ 0)
    (he : relative u k = k) (ha : 4*relative u G + 2*k^2 = 0) :
    ∃ V w, End (relative (-u)) k (G*k⁻¹^2) w V := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hn := hk.ne_zero
  let D := relative (-u)
  have hd (a : Germ) : D a = -relative u a := by
    rw [show D = relative (-u) from rfl,relative_apply,relative_apply]
    field_simp
  have ht : Transcendental ℂ k⁻¹ := by
    intro h
    exact hk (by simpa only [inv_inv] using h.inv)
  obtain ⟨V,hb,hs⟩ := over_zero ht
  have hi : D k⁻¹ = k⁻¹ := by
    rw [D.leibniz_inv,smul_eq_mul,hd,he]
    field_simp
  have hr : Res D V.valuation k⁻¹ 0 := Res.of_small (.eigen hs 1 (by rw [map_one,one_mul,hi]))
  have hc : coeff D (G*k⁻¹^2) = 0 := by
    rw [coeff,D.leibniz,Origin.d_sq,hi,smul_eq_mul,smul_eq_mul,hd]
    field_simp
    linear_combination ha
  obtain ⟨c,hc'⟩ := relative_constants (neg_ne_zero.mpr hu) _ (forced_DG hn
    (show D k = -k by rw [hd,he]) hc)
  refine ⟨V,0,hb,hs,?_,⟨0,by simp,Res.zero⟩,?_⟩
  · have h₁ := ((Res.const c).mul (hr.mul hr)).add (Res.const (-1/4))
    rw [←hc',map_div₀,map_neg,map_one,map_ofNat,zero_mul,mul_zero,zero_add] at h₁
    convert h₁ using 1
    field_simp
    ring
  · change D (coeff D (G*k⁻¹^2)) = _
    rw [hc,map_zero,mul_zero]


end

end QS.ParticularAlg.ConicEnd
