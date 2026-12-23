module

public import QS.Proofs.TransverseAlgCoeff
public import QS.Proofs.TransverseAlgForced
public import QS.Proofs.MixedArcAffine
public import QS.Proofs.TransverseInvFalling
import QS.Lib.MomentFieldPowerPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The logarithmic derivative of an algebraic function at K infinity. Apply the power rule on a
finite subextension only. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Tilt

variable {J : F} {o : F → ℚ}

open QS.RankMixed.MixedArc in
/-- Euler logarithmic derivative on any algebraic curvature curve.
This is also used after taking the first residue. -/
theorem curve_log {K : F} {D : F → F} (h : IsRealDeriv D) (hk : D K = 2*K)
    (nk : K ≠ 0) (hj : J^2 = -1) (v : Over o) (pole : o K = -1)
    {f : F} (hf : f ∈ closure (QS.RankMixed.MixedArc.coeff J K)) (nf : f ≠ 0) :
    Higher o (D f/f + 2*(o f:F)) 0 := by
  let L := IntermediateField.adjoin ℝ ({J,K,f} : Set F)
  have sub : L ≤ closure (QS.RankMixed.MixedArc.coeff J K) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · exact le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
    · exact le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
    · exact hf
  have k : K ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have i : J ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have x : f ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have nr : D K ≠ 0 := by rw [hk]; exact mul_ne_zero two_ne_zero nk
  obtain ⟨u,θ,σ,ps,nu,ou,rule⟩ := exists_power_rule_data h hj
    (h.deriv_eq_zero_of_sq_eq_neg_one hj) i
    ⟨{J,K,f},by simp,rfl⟩ k nr (fun _ ha => in_closure.mp (sub ha)) v.toIsOrder
    (v.complex hj) ⟨K,k,nk,by rw [pole]; norm_num⟩
  have t := rule K k nk
  rw [hk,pole,Rat.cast_neg,Rat.cast_one,neg_one_mul] at t
  have hr := v.add_exact (mul_ne_zero (neg_ne_zero.mpr nu) nk)
    (show o (-u*K) = -1-θ by
      rw [v.mul _ _ (neg_ne_zero.mpr nu) nk,v.neg nu,ou,pole]
      ring) t (by linarith)
  rw [add_sub_cancel,v.mul _ _ two_ne_zero nk,v.numOrd 2,pole] at hr
  have th : θ = 0 := by linarith [hr.2]
  subst θ
  have b : OrdGe o (2+u) σ := by
    have a := v.ge_div t nk
    rw [show (2*K - -u*K)/K = 2+u by field_simp; ring,pole] at a
    exact a.mono (by linarith)
  have a := v.ge_div (rule f x nf) nf
  rw [show (D f - (o f:F)*u*f)/f = D f/f - (o f:F)*u by
    rw [sub_div,mul_div_cancel_right₀ _ nf]] at a
  have c : OrdGe o ((o f:F)*(2+u)) σ := (v.ge_mul (v.rational _) b).mono (by linarith)
  refine ⟨σ,ps,?_⟩
  rw [show D f/f+2*(o f:F) = D f/f - (o f:F)*u + (o f:F)*(2+u) by ring]
  exact v.ge_add (a.mono (by linarith)) c

end Tilt

end

end QS.RankTransverse.V
