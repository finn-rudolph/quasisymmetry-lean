module

public import QS.Lib.ClockCurveExclusionTerms
public import QS.Lib.ClockCurveExclusionExceptional
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! In the exceptional zero case the tilt numerator A is regular at ordinary places. Laurent
descent suffices there, so separability and the order-two coefficient test can be reserved for
the finite nonzero case. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField ActiveClock IntermediateField
open scoped ComplexConjugate

noncomputable section

def LaurentA (u : Curve) (r L : ℂ) := ∃ a : ℂ, conj a = a ∧
  u.scaledA = c a + u.topA r L + laurentConj (u.topA r L)

variable {u : Curve} {r L : ℂ}

theorem Common.laurentA (h : u.Common r L) (ho : Ordinary u.z u.A)
    (hi : ∀ p : EndPlace u, IntegralTop p r L) : u.LaurentA r L := by
  have ha : Ordinary u.z u.scaledA := fun v hv =>
    v.reg.mul_mem (v.reg.pow_mem (v.const _) _) (ho v hv)
  have hp (v : Place) (hv : 0 ≤ v.o u.z) : u.topA r L ∈ v.reg :=
    v.reg.mul_mem (v.reg.neg_mem (v.const _)) (v.reg.sub_mem
      (v.reg.add_mem (v.reg.mul_mem (v.const _) (v.reg.pow_mem (Or.inr hv) _))
        (v.reg.mul_mem (v.const _) (Or.inr hv)))
      (v.reg.mul_mem (v.const _) (Or.inr hv)))
  have hc : laurentConj u.scaledA = u.scaledA := by
    rw [scaledA,map_mul,map_pow,u.cn',u.cA]
  obtain ⟨a,he,hc'⟩ := u.phase.laurent hc ha (fun v hv => hp v hv.ge)
    (fun v hv => hp v hv.le) (fun v hv => (hi ⟨v,hv⟩).angle (h _))
  exact ⟨a,hc',he⟩

theorem LaurentA.rational (h : u.LaurentA r L) : u.A ∈ adjoin ℂ {u.z} := by
  let S := adjoin ℂ {u.z}
  have hz : u.z ∈ S := mem_adjoin_simple_self _ _
  have ht : u.topA r L ∈ S :=
    mul_mem (neg_mem (C_mem _ _)) (sub_mem
      (add_mem (mul_mem (C_mem _ _) (pow_mem hz _)) (mul_mem (C_mem _ _) hz))
      (mul_mem (C_mem _ _) hz))
  have hc : laurentConj (u.topA r L) ∈ S := by
    simp only [topA,topK,topF,map_mul laurentConj,map_neg laurentConj,map_sub laurentConj,
      map_add laurentConj,map_pow laurentConj,conj_c,u.phase.star]
    exact mul_mem (neg_mem (C_mem _ _)) (sub_mem
      (add_mem (mul_mem (C_mem _ _) (pow_mem (inv_mem hz) _)) (mul_mem (C_mem _ _) (inv_mem hz)))
      (mul_mem (C_mem _ _) (inv_mem hz)))
  obtain ⟨a,_,he⟩ := h
  have hm : u.scaledA ∈ S := he.symm ▸ (show c a + u.topA r L + laurentConj (u.topA r L) ∈ S
    from add_mem (add_mem (C_mem _ _) ht) hc)
  have hn : u.scaledA / c u.n^2 ∈ S := div_mem hm (pow_mem (C_mem _ _) _)
  rwa [scaledA,mul_div_cancel_left₀ _ (pow_ne_zero 2 u.cn)] at hn

theorem reg_A {v : Place} (hK : u.K ∈ v.reg) (hF : u.F ∈ v.reg) : u.A ∈ v.reg := by
  have hm : u.A^2 ∈ v.reg := by
    rw [show u.A^2 = 2*u.K*u.F - u.K^2 - 1 by rw [u.F_id]; ring]
    exact v.reg.sub_mem (v.reg.sub_mem (v.reg.mul_mem
      (v.reg.mul_mem (ofNat_mem _ _) hK) hF) (v.reg.pow_mem hK _)) v.reg.one_mem
  by_cases hn : u.A = 0
  · exact Or.inl hn
  have hv := (v.mem.mp hm).resolve_left (pow_ne_zero 2 hn)
  rw [v.law.pow hn] at hv
  exact Or.inr (nonneg_of_mul_nonneg_right hv (by norm_num))

end

end QS.ClockCurve.Curve
