module

public import QS.Lib.ParticularAlgBounded
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

/-! At the signed direction X/p=0, Q₂ controls a logarithmic derivative. Working at k=∞ avoids using
the other end of the curve. Here D = −k d/dk and the sign of w is fixed by D(coeff) = −w coeff. -/

variable {D : Derivation ℂ Germ Germ} {k g w : Germ} {V : ValuationSubring Germ}

def coeff (D : Derivation ℂ Germ Germ) (g : Germ) := 8*g - 4*D g + 2

structure End (D : Derivation ℂ Germ Germ) (k g w : Germ) (V : ValuationSubring Germ) : Prop where
  trivial : ∀ c : ℂ, V.valuation (algebraMap ℂ Germ c) ≤ 1
  small : V.valuation k⁻¹ < 1
  unit : Res D V.valuation g (-1/4)
  direction : ∃ a : ℂ, 0 ≤ a.re ∧ Res D V.valuation w a
  radial : D (coeff D g) = -w * coeff D g

theorem base_inv (k : Germ) : base k⁻¹ = base k := by
  apply le_antisymm
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      (inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using inv_mem
      (show k⁻¹ ∈ base k⁻¹ from IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))

theorem End.forced (h : End D k g w V) (hn : k ≠ 0)
    (he : D k = -k) (hg : g ∈ alg k) : coeff D g = 0 := by
  have hi : D k⁻¹ = k⁻¹ := by
    rw [D.leibniz_inv,smul_eq_mul,he]
    field_simp
  have h₈ : Res D V.valuation 8 8 := by simpa only [map_ofNat] using Res.const (D := D) (v := V.valuation) 8
  have h₄ : Res D V.valuation 4 4 := by simpa only [map_ofNat] using Res.const (D := D) (v := V.valuation) 4
  have h₂ : Res D V.valuation 2 2 := by simpa only [map_ofNat] using Res.const (D := D) (v := V.valuation) 2
  have hs := ((h₈.mul h.unit).sub (h₄.mul h.unit.deriv)).add h₂
  rw [show (8:ℂ)*(-1/4)-4*0+2=0 by norm_num] at hs
  have h₀ : V.valuation (coeff D g) < 1 := hs.lt h.trivial
  by_contra hc
  obtain ⟨a,ha,hw⟩ := h.direction
  have hd : D k ∈ alg k := by rw [he]; exact neg_mem (self_mem _)
  have hb : coeff D g ∈ alg k :=
    add_mem (sub_mem (mul_mem (ofNat_mem _ 8) hg)
      (mul_mem (ofNat_mem _ 4) (derivation_mem hd hg))) (ofNat_mem _ 2)
  have halg : IsAlgebraic (base k⁻¹) (coeff D g)⁻¹ := by
    rw [base_inv]
    exact mem_algebraicClosure_iff.mp (inv_mem hb)
  have hr : 1 * D (coeff D g)⁻¹ = w*(coeff D g)⁻¹ := by
    rw [one_mul,D.leibniz_inv,smul_eq_mul,h.radial]
    field_simp
  have hl := bounded_of_log ha h.trivial h.small (inv_ne_zero hn) hi hr Res.one hw halg
  rw [map_inv₀] at hl
  exact hl.not_gt (one_lt_inv₀ ((V.valuation.pos_iff).mpr hc) |>.mpr h₀)

theorem forced_DG {G : Germ} (hn : k ≠ 0) (he : D k = -k)
    (h : coeff D (G*k⁻¹^2) = 0) : D (G+k^2/4) = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hi : D k⁻¹ = k⁻¹ := by
    rw [D.leibniz_inv,smul_eq_mul,he]
    field_simp
  have hf : D (4⁻¹) = 0 := by
    simpa only [map_inv₀, map_ofNat] using D.map_algebraMap ((4:ℂ)⁻¹)
  simp only [coeff, pow_two, D.leibniz,hi,smul_eq_mul] at h
  rw [div_eq_mul_inv,map_add,D.leibniz,hf,smul_zero,zero_add,smul_eq_mul,
    pow_two,D.leibniz,he,smul_eq_mul]
  field_simp at h
  linear_combination -h/4

end

end QS.ParticularAlg.Signed
