module

public import QS.Proofs.AlgSignedLimitFast
public import QS.Proofs.AlgSignedLimitResidue
import Mathlib.Tactic.Ring

/-! Selection of a pole of p over generic k. In the dependent case
the choice of place is arbitrary. Otherwise keep X bounded. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Tilt Speed Signed Local

variable {V : ValuationSubring Germ} {k n x p T i j pp d f U H r z : Germ}
  (h : Data k n x p T i j pp d f U H)

def First (k n x p T d U H : Germ) : Prop :=
    ∃ (V : ValuationSubring Germ) (r z : Germ) (R : Type) (_ : Field R) (_ : Algebra ℂ R)
      (q : Collapse (localA k n p T U z) V (relative r) R),
      Place V k p T z ∧ Over q ∧ Image q p⁻¹ 0 ∧ speed p r ∈ localA k n p T U z ∧
      ((r=p ∧ z=x*p⁻¹) ∨ (r=x ∧ z=p*x⁻¹ ∧ Image q z 0 ∧ gamma k d U H = 0))

include h

theorem large (v : Place V k p T (p*x⁻¹)) (hv : V.valuation (p*x⁻¹) < 1)
    (vx : Pole k x V) (halg : IsAlgebraic (extended k x) p) : First k n x p T d U H := by
  have hg := fast_vanish h v hv vx halg
  let A := localA k n p T U (p*x⁻¹)
  have mb : x*x⁻¹ ∈ A := by rw [mul_inv_cancel₀ h.xn];exact one_mem _
  have ma : p*x⁻¹ ∈ A := Local.zIn
  have mq : gamma k d U H*x^2*p⁻¹*x⁻¹ ∈ A := by simp [hg]
  have mw := speed_mem h (fun _ m => Local.baseIn m) ma mb Local.cIn Local.tIn mq idIn
  have mr : x⁻¹ ∈ A := by
    simpa only [mul_right_comm p x⁻¹ p⁻¹,mul_inv_cancel₀ h.pn,one_mul] using
      (mul_mem ma (show p⁻¹ ∈ A from Local.cIn))
  have ml : logX k n x p T x ∈ A := add_mem mb (mul_mem (mul_mem (tail_mem h) ma) mr)
  have mz : relative x (p*x⁻¹) ∈ A := by rw [dlarge h];exact mul_mem ma (sub_mem mw ml)
  have hs := stable h v ma mb mw mz
  obtain ⟨R,_,_,_,q,hπ,hc,hz⟩ := project hs (bounded h v) Local.cIn ma
    (by simpa using v.toPole.inverse.diff) hv ⟨_,neg_mem mw,dc _ _⟩
    ⟨_,sub_mem mw ml,0,zero_mem _,by rw [dlarge h,mul_zero,add_zero]⟩
  obtain ⟨ho,hf⟩ := all_alg h q hc hπ (Or.inr hz)
  exact ⟨V,x,p*x⁻¹,R,hf.toField,_,q,v,ho,hc,mw,Or.inr ⟨rfl,rfl,hz,hg⟩⟩

theorem normal (v : Place V k p T (x*p⁻¹))
    (halg : IsAlgebraic (above k p) (x*p⁻¹) ∨ V.valuation (x*p⁻¹) < 1) :
    First k n x p T d U H := by
  let A := localA k n p T U (x*p⁻¹)
  have ma : p*p⁻¹ ∈ A := by rw [mul_inv_cancel₀ h.pn];exact one_mem _
  have mb : x*p⁻¹ ∈ A := Local.zIn
  have mq : gamma k d U H*x^2*p⁻¹*p⁻¹ ∈ A := by
    rw [show gamma k d U H*x^2*p⁻¹*p⁻¹=gamma k d U H*(x*p⁻¹)^2 by ring]
    exact mul_mem (Local.baseIn (gamma_mem h)) (pow_mem mb 2)
  have mw := speed_mem h (fun _ m => Local.baseIn m) ma mb Local.cIn Local.tIn mq idIn
  have mz : relative p (x*p⁻¹) ∈ A := by
    rw [dnormal h]
    exact add_mem (mul_mem mb (sub_mem mb mw)) (mul_mem Local.cIn (tail_mem h))
  have hs := stable h v ma mb mw mz
  have hx : V.valuation p⁻¹ < 1 := by simpa using v.toPole.inverse.diff
  suffices ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (_ : IsDomain R)
      (q : Collapse A V (relative p) R), Function.Surjective q.proj ∧ Image q p⁻¹ 0 ∧
        (IsAlgebraic (above k p) (x*p⁻¹) ∨ Image q (x*p⁻¹) 0) by
    obtain ⟨R,_,_,_,q,hπ,hc,hz⟩ := this
    obtain ⟨ho,hf⟩ := all_alg h q hc hπ hz
    exact ⟨V,p,x*p⁻¹,R,hf.toField,_,q,v,ho,hc,mw,Or.inl ⟨rfl,rfl⟩⟩
  rcases halg with ht | ht
  · obtain ⟨R,_,_,_,q,hπ,hc,_⟩ := project hs (bounded h v) Local.cIn (zero_mem A) hx
      (by simp) ⟨_,neg_mem mw,dc _ _⟩ ⟨0,zero_mem _,0,zero_mem _,by simp⟩
    exact ⟨R,_,_,inferInstance,q,hπ,hc,Or.inl ht⟩
  obtain ⟨R,_,_,_,q,hπ,hc,hz⟩ := project hs (bounded h v) Local.cIn mb hx ht
    ⟨_,neg_mem mw,dc _ _⟩ ⟨_,sub_mem mb mw,_,tail_mem h,dnormal h⟩
  exact ⟨R,_,_,inferInstance,q,hπ,hc,Or.inr hz⟩

theorem first : First k n x p T d U H := by
  have hx : x ∉ alg k :=
    fun hx => h.hp (conic_tilt h.hG h.hg h.hk.ne_zero h.hn h.hm h.hs h.Dk h.DX hx)
  by_cases he : IsAlgebraic (extended k x) p
  · obtain ⟨V,v⟩ := pole_of_trans h.hp
    rcases le_or_gt (V.valuation x) (V.valuation p) with hb | hb
    · have hv : V.valuation (x*p⁻¹) ≤ 1 := by
        rw [map_mul,map_inv₀,←div_eq_mul_inv]
        exact (div_le_one₀ (zero_lt_one.trans v.large)).mpr hb
      refine normal h (make_place v h.hG hv) (Or.inl ?_)
      have hp : Transcendental (alg k) p :=
        (Algebra.IsAlgebraic.transcendental_iff (base k) (alg k)).mp
          (fun hh => h.hp (mem_algebraicClosure_iff.mpr hh))
      have h₀ : IsAlgebraic (extended k p) x :=
        IntermediateField.isAlgebraic_adjoin_iff.mpr (exchange hp he)
      have h₁ : extended k p = above k p := by
        apply le_antisymm
        · apply IntermediateField.adjoin_simple_le_iff.mpr
          simpa only [inv_inv] using inv_mem (show p⁻¹ ∈ above k p from
            IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
        · exact IntermediateField.adjoin_simple_le_iff.mpr
            (inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))
      rw [h₁] at h₀
      exact h₀.mul (isAlgebraic_algebraMap (⟨p⁻¹,IntermediateField.subset_adjoin _ _
        (Set.mem_singleton _)⟩ : above k p))
    have hv : V.valuation (p*x⁻¹) < 1 := by
      rw [map_mul,map_inv₀,←div_eq_mul_inv]
      exact (div_lt_one₀ (zero_lt_one.trans (v.large.trans hb))).mpr hb
    exact large h (make_place v h.hG hv.le) hv ⟨v.base_unit,v.large.trans hb⟩ he
  obtain ⟨V,v⟩ := free_exists hx he
  have hv : V.valuation (x*p⁻¹) < 1 := by
    rw [map_mul,v.unit _ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) h.xn,
      one_mul,map_inv₀]
    exact inv_lt_one_of_one_lt₀ v.large
  exact normal h (make_place v.toPole h.hG hv.le) (Or.inr hv)

end

end QS.ParticularAlg.ConicEnd
