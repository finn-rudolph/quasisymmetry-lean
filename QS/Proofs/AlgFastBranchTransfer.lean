module

public import QS.Lib.ParticularAlgOrbit
public import QS.Lib.ParticularAlgResidues
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The boundary equation for the fast branch. Work at an arbitrary prime
of the affine chart. This includes generic points of boundary curves
and does not require a smoothness or a normality hypothesis. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open LaurentSeries TaylorField

noncomputable section

theorem centered {L : Type} [Field L] (A : Subring L) (P : Ideal A) [P.IsPrime] :
    ∃ V : ValuationSubring L, A ≤ V.toSubring ∧
      ∀ x : A, V.valuation (x : L) < 1 ↔ x ∈ P := by
  let B := (LocalSubring.ofPrime A P).toSubring
  obtain ⟨V,hV⟩ := (LocalSubring.ofPrime A P).exists_le_valuationSubring
  let i : B →+* V := Subring.inclusion hV.1
  refine ⟨V,(LocalSubring.le_ofPrime A P).trans hV.1,fun x => ?_⟩
  rw [← V.mem_nonunits_iff]
  change (↑(i (algebraMap A B x)) : L) ∈ V.nonunits ↔ _
  rw [V.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact ⟨fun h => Classical.byContradiction fun hn => h (((IsLocalization.AtPrime.isUnit_to_map_iff B P x).mpr
    hn).map i), fun h hu => ((IsLocalization.AtPrime.isUnit_to_map_iff B P x).mp
      (hV.2.1 _ hu)) h⟩

variable {N : Germ} {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem scaled_small (hv : PoleBound N) (v : Valuation Germ Γ)
    (hc : ∀ a : ℂ, v (algebraMap ℂ Germ a) ≤ 1)
    {c H : Germ} (hs : v c < 1) (hh : v H ≤ 1) (hf : v (H*N) ≤ 1) :
    v (c * (H * derivative ℂ N)) < 1 := by
  have h : v (derivative ℂ N) ≤ max 1 (v N) := hv Germ (orbit N).val Γ v hc
  rw [map_mul] at hf
  rw [map_mul, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right zero_le ?_) hs
  apply le_trans (mul_le_mul_of_nonneg_left h zero_le)
  rcases le_total 1 (v N) with ha|ha
  · rwa [max_eq_right ha]
  · rwa [max_eq_left ha, mul_one]

variable {A : Subalgebra ℂ Germ} {K : Type} [CommRing K] [IsDomain K] [Algebra ℂ K]

/-- If H = 1/L, g = δL/L and F = HN, the modified equation holds on c = 0. -/
theorem transfer (hv : PoleBound N) (δ : Derivation ℂ A A)
    (c H g F : A) (hδ : ∀ a : A, (δ a).val = c.val * derivative ℂ a.val)
    (hH : δ H = -g * H) (hF : F.val = H.val * N)
    (χ : A →ₐ[ℂ] K) (hc : χ c = 0) : χ (δ F) + χ g * χ F = 0 := by
  let P : Ideal A.toSubring := RingHom.ker χ
  let _ : P.IsPrime := RingHom.ker_isPrime χ
  obtain ⟨V,hV,hP⟩ := centered A.toSubring P
  have hb (a : A) : V.valuation a.val ≤ 1 := (V.valuation_le_one_iff _).mpr (hV a.property)
  have h := scaled_small hv V.valuation (fun a => hb (algebraMap ℂ A a)) ((hP c).mpr hc)
    (hb H) (hF ▸ hb F)
  have he : (δ F + g * F).val = c.val * (H.val * derivative ℂ N) := by
    have h₀ := hδ H
    rw [hH,Subalgebra.coe_mul,Subalgebra.coe_neg] at h₀
    rw [Subalgebra.coe_add,Subalgebra.coe_mul,hδ,hF,derivative_mul]
    linear_combination -N * h₀
  rw [← he] at h
  rw [← map_mul,← map_add]
  exact (hP _).mp h

/-- The two stationary directions of P have nonzero top residual
and nonzero multiplier. Only these two uses of N occur in P. -/
theorem stationary (rate u f : ℂ)
    (cases : (rate = 2/3 ∧ u = -145/117 ∧ f = -4096*(1+u)/243) ∨
      (rate = 1 ∧ u = 0 ∧ f = -36*u^2-420*u-384))
    (h : (0:ℂ) + (7*rate)*f = 0) : False := by
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num at h

end

end QS.ParticularAlg.Fast.Branch
