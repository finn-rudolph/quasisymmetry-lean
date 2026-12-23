module

public import QS.Proofs.MixedArcProjection
public import QS.Proofs.MixedArcDependentSetup
public import QS.Proofs.MixedArcFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! At a high projection pole, δ = D/x preserves orders. The full coefficient field embeds into the residue field. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

open QS.MomentField.Puiseux Polynomial

variable {v : Place K} {I L N w G iw m f x y : K} {D : K → K} {c : Profile}
variable {d : ℚ}

namespace HighProjection

variable (h : HighProjection v I L N c w iw m f x y d)

def germ (h : HighProjection v I L N c w iw m f x y d) : Germ K where
  v := v
  F := closure (cube I L N m)
  D := radial v.D x
  hd := radial_deriv v.hd x
  closed := fun _ ha => div_mem (h.field.deriv _ ha) h.field.mx
  preserve := fun ha hb =>
    ((h.cone.rate h.system h.large.le h.hx.bound (in_closure.mp ha) hb).div h.hx).mono (by linarith)

include h

theorem const_field : base I L N ≤ h.germ.F := by
  apply le_trans _ (le_closure _)
  apply IntermediateField.adjoin.mono
  intro a ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha ⊢
  tauto

theorem trivial {a : K} (ha : a ∈ base I L N) (ha0 : a ≠ 0) : h.germ.v.Exact a 0 :=
  ⟨ha0,h.cone.trivial _ ha ha0⟩

theorem free : Free h.germ L := by
  have hL : L ∈ base I L N := IntermediateField.subset_adjoin ℝ _ (by simp)
  have ht : L ∉ acl {I} := fun e => h.cone.ind.left (acl_mono (by simp) e)
  have htr : Transcendental ℝ L := by
    intro ha
    exact ht ((mem_acl _ _).mpr (ha.extendScalars (by
      exact (algebraMap ℝ (IntermediateField.adjoin ℝ ({I} : Set K))).injective)))
  refine ⟨⟨h.const_field hL,(h.trivial hL htr.ne_zero).bound⟩,?_⟩
  intro f hf
  apply h.trivial _ (fun he => htr ⟨f,hf,he⟩)
  clear hf
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C]
    exact mul_mem ((base I L N).algebraMap_mem _) (pow_mem hL n)

theorem mL : L ∈ h.germ.F := h.const_field (IntermediateField.subset_adjoin ℝ _ (by simp))
theorem mN : N ∈ h.germ.F := h.const_field (IntermediateField.subset_adjoin ℝ _ (by simp))

theorem n_unit : h.germ.v.Exact N 0 := by
  apply h.trivial (IntermediateField.subset_adjoin ℝ _ (by simp))
  rw [h.cone.hN]
  exact div_ne_zero h.cone.hg.ne (pow_ne_zero _ h.cone.hm.ne)

theorem t_order : v.Exact (m*x⁻¹) (-1-d) := by
  convert h.cone.hm.mul h.hx.inv using 1; ring

theorem angle : ∃ i ∈ h.germ.F, (i = I ∨ i = -I) ∧ i^2 = -1 ∧ h.germ.Van (y*x⁻¹-i) := by
  have ha := h.system.hC.I_sq
  have hi := h.field.mi
  have hz := mul_mem h.field.my (inv_mem h.field.mx)
  have hz' : v.Exact (y*x⁻¹) 0 := by convert h.hy.mul h.hx.inv using 1; ring
  have hI : v.Exact I 0 := by
    apply h.trivial (IntermediateField.subset_adjoin ℝ _ (by simp))
    intro h0; rw [h0] at ha; norm_num at ha
  have h1 : h.germ.Reg (y*x⁻¹-I) := ⟨sub_mem hz hi,hz'.bound.sub hI.bound⟩
  have h2 : h.germ.Reg (y*x⁻¹- -I) := ⟨sub_mem hz (neg_mem hi),hz'.bound.sub hI.bound.neg⟩
  have hv : h.germ.Van ((y*x⁻¹-I)*(y*x⁻¹- -I)) := by
    refine ⟨mul_mem h1.mem h2.mem,?_⟩
    change v.Small _ _
    rw [show (y*x⁻¹-I)*(y*x⁻¹- -I) = (x^2+y^2)*(x⁻¹)^2 by
      have := h.hx.ne
      field_simp
      linear_combination -x^2*ha]
    exact (h.cone.hg.mul (h.hx.inv.pow 2)).bound.small (by push_cast; linarith [h.large])
  rcases vanish_or h1 h2 hv with ha1|ha2
  · exact ⟨I,hi,.inl rfl,ha,ha1⟩
  · exact ⟨-I,neg_mem hi,.inr rfl,by rw [neg_sq,ha],ha2⟩

end HighProjection

end
end QS.RankMixed.MixedArc
