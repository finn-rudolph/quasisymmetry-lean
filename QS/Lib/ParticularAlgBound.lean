module

public import QS.Lib.ParticularAlgSlow
public import QS.Lib.ParticularAlgRealize
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries Joint Speed Tilt

noncomputable section

variable {V : ValuationSubring Germ} {k x p T j g n i b pp d f H y : Germ}
  {A : Subalgebra ℂ Germ} {δ : Derivation ℂ Germ Germ}

theorem dependent_bound (r : Forced k n x p T i b pp d f H)
    (v : Pole k x V) (hl : 1 < V.valuation p)
    (ha : IsAlgebraic (extended k x) p) (hs : Near V.valuation (x*p⁻¹) 0) :
    V.valuation (spin p T*p⁻¹) ≤ 1 := by
  obtain ⟨j,hj,ht⟩ := sign_at_pole v hl r.hG
  have h : Cone V k x p T j (x*p⁻¹) := ⟨v,hj,hl,ht,hs,Or.inl rfl⟩
  obtain ⟨hi,hb⟩ := h.first r ha (.inl rfl)
  have ha' : Joint.A (k^2) d n ∈ alg k := div_mem (mul_mem
    (sub_mem (r.rd.fixed.mem k) (ofNat_mem _ 3)) (pow_mem (pow_mem (self_mem k) 2) 2))
    (mul_mem (ofNat_mem _ 4) r.hm)
  obtain ⟨hu',ht'⟩ := constMem r
  have hc : Near V.valuation p⁻¹ 0 := h.c.near
  have hx : V.valuation (Joint.A (k^2) d n * (x^2*p⁻¹)) ≤ 1 := by
    rcases le_or_gt (V.valuation (x^2*p⁻¹)) 1 with he | he
    · exact ((v.base ha').mul (Near.refl he)).le
    have hg : Near V.valuation (p*x⁻¹^2) 0 := by
      apply Near.zero
      simpa only [← map_inv₀,mul_inv_rev,inv_inv,inv_pow] using inv_lt_one_of_one_lt₀ he
    have o : Cone V k x p T j (p*x⁻¹^2) := ⟨v,hj,hl,ht,hg,Or.inr (Or.inl rfl)⟩
    rw [o.second r ha rfl hi hb]
    simp [Joint.A]
  have he := ((Near.refl hx).add ((v.base hu').mul ht)).add ((v.base ht').mul hc)
  rw [forcedSpin r hi hb,add_mul,add_mul,mul_assoc (Joint.A (k^2) d n),mul_assoc (C (k^2) (norm p T) d)]
  exact he.le

end

end QS.ParticularAlg.Signed
