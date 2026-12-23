module

public import QS.Proofs.TransverseAlgFiber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Choose the X pole with order of p fixed to -3 in the independent case, as in
QS.Lib.ParticularAlgFiber. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Tilt

open QS.MomentField.Puiseux QS.MixedArc QS.RankMixed.MixedArc

variable {z : Jet F} {J : F}

theorem free_ratio (hx : Transcendental (z.base J) z.X) (hp : z.p ∉ field z J) :
    Transcendental (pairBase J z.K (z.p/z.X^3)) z.X := by
  rw [← base_eq] at hx
  intro e
  have h : z.X ∉ acl (unitBase J z.K : Set F) := by
    rw [mem_acl,IntermediateField.adjoin_self]
    exact hx
  have r : z.p/z.X^3 ∈ acl (insert z.X (unitBase J z.K : Set F)) :=
    acl_exchange ((mem_acl _ _).mpr e) h
  have a : z.p/z.X^3 ∈ field z J := in_closure.mpr ((mem_acl _ _).mp r)
  have b := mul_mem a (pow_mem (memX (z := z) (J := J)) 3)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hx.ne_zero)] at b
  exact hp b

theorem cubic (h : Flow z) (hk : z.D z.K ≠ 0) (hj : J^2 = -1)
    (hx : Transcendental (z.base J) z.X) :
    ∃ v : QS.MixedArc.Place F, v.D = z.euler ∧ PairPlace v J z.K z.X ∧
      (z.p ∈ field z J ∨ v.Exact z.p (-3)) := by
  obtain ⟨v,dv,q⟩ := fiber h hk hj hx
  by_cases hp : z.p ∈ field z J
  · exact ⟨v,dv,q,.inl hp⟩
  obtain ⟨o,ho,hu,hx'⟩ := exists_order_pole (free_ratio hx hp)
  have hi : IntermediateField.adjoin ℝ ({J} : Set F) ≤ unitBase J z.K :=
    IntermediateField.adjoin.mono _ _ _ (by simp)
  have di := h.euler.deriv_eq_zero_of_sq_eq_neg_one hj
  let w := constantsPlace h.euler di o ho (fun c hc => hu c (unit_sub (hi hc)))
  have x : w.Exact z.X (-1) := ⟨hx.ne_zero,hx'⟩
  refine ⟨w,rfl,⟨di,q.hG,q.hz,fun c hc => hu c (unit_sub hc),x⟩,.inr ?_⟩
  have pn : z.p ≠ 0 := fun e => hp (e.symm ▸ zero_mem (field z J))
  have a : w.Exact (z.p/z.X^3) 0 :=
    ⟨div_ne_zero pn (pow_ne_zero _ hx.ne_zero),hu _ (IntermediateField.subset_adjoin ℝ _
      (by simp)) (div_ne_zero pn (pow_ne_zero _ hx.ne_zero))⟩
  have b := a.mul (x.pow 3)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hx.ne_zero)] at b
  norm_num at b
  exact b

variable [CharZero LField]

theorem offset_ne {w : Jet (PowerSeries ℝ)} (hw : Germ w) :
    offset (complexJet w) ≠ 0 := by
  intro e
  have h : 4*(complexJet w).G+(complexJet w).K = 0 := by
    unfold offset at e
    linear_combination 4*e
  have t : 4*w.G+w.K = 0 := by
    apply QS.TaylorField.realToLaurent_injective
    rw [map_add,map_mul,map_ofNat,map_zero,Jet.G,map_add,map_pow,map_pow]
    exact h
  have l := congrArg PowerSeries.constantCoeff t
  rw [map_add,map_mul,map_ofNat,map_zero] at l
  linarith [hw.spin,hw.positive]

end Tilt

end

end QS.RankTransverse.V
