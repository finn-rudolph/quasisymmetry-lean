module

public import QS.Proofs.MixedArcPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Choosing a pole of m on a residue curve with Dm = 1. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

variable {D : K → K} {I m : K}

theorem second_place (hd : IsRealDeriv D) (hi : I^2 = -1) (di : D I = 0)
    (dm : D m = 1) (ha : ∀ x : K, IsAlgebraic (coeff I m) x) (x h f u : K) :
    ∃ v : Place K, v.D = D ∧ v.Exact m (-1) ∧ v.θ = -1 ∧
      m ∈ v.L ∧ x ∈ v.L ∧ h ∈ v.L ∧ f ∈ v.L ∧ u ∈ v.L := by
  let F := IntermediateField.adjoin ℝ ({I,m,x,h,f,u} : Set K)
  have hiF : I ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hm : m ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hx : x ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hh : h ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hf : f ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hu : u ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hki : IntermediateField.adjoin ℝ ({I} : Set K) ≤ coeff I m :=
    IntermediateField.adjoin.mono _ _ _ (by simp)
  have hk : coeff I m ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ham
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ham
    rcases ham with h|h <;> rw [h]
    exacts [hiF,hm]
  have hcl : ∀ a ∈ F, D a ∈ F := by
    intro a h
    refine deriv_alg hd hk (P := fun z => z ∈ F) (zero_mem _) (fun h₁ h₂ => add_mem h₁ h₂)
      (fun h₁ h₂ => mul_mem h₁ h₂) ?_ h (ha a)
    intro b hb
    refine hd.deriv_mem_of_adjoin_le hk ?_ hb
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with h1|h1 <;> rw [h1]
    · rw [di]; exact zero_mem _
    · rw [dm]; exact one_mem _
  have hn : D m ≠ 0 := by rw [dm]; exact one_ne_zero
  have ht : Transcendental (IntermediateField.adjoin ℝ ({I} : Set K)) m := by
    intro h
    apply hn
    refine deriv_alg hd (hki.trans hk) (P := fun z => z = 0) rfl
      (fun h₁ h₂ => by rw [h₁,h₂,add_zero]) (fun h₁ _ => by rw [h₁,zero_mul]) ?_ hm h
    intro a ha
    induction ha using IntermediateField.adjoin_induction with
    | mem a h => rw [Set.mem_singleton_iff.mp h,di]
    | algebraMap c => exact hd.const c
    | add a b _ _ ih jh => rw [hd.add,ih,jh,zero_add]
    | mul a b _ _ ih jh => rw [hd.mul,ih,jh,zero_mul,mul_zero,zero_add]
    | inv a _ ih =>
      by_cases h0 : a=0
      · rw [h0,inv_zero,hd.zero]
      rw [hd.inv h0,ih,neg_zero,zero_mul]
  obtain ⟨o,ho,hk',om⟩ := exists_order_pole ht
  have hfg : ∃ S : Set K, S.Finite ∧ F = IntermediateField.adjoin ℝ S :=
    ⟨{I,m,x,h,f,u}, by simp, rfl⟩
  obtain ⟨z,θ,σ,hp⟩ := exists_power_rule hd hi di hiF hfg hcl hm hn (fun a _ => ha a) ho hk'
    ⟨m,hm,ht.ne_zero,by rw [om]; norm_num⟩
  let v : Place K := ⟨D,hd,F,I,o,ho,hk',z,θ,σ,hp⟩
  have he : v.Exact m (-1) := ⟨ht.ne_zero,om⟩
  refine ⟨v,rfl,he,?_,hm,hx,hh,hf,hu⟩
  have h := he.deriv hm (by norm_num)
  rw [show v.D m = 1 from dm] at h
  linarith [h.eq v.one]

end
end QS.RankMixed.MixedArc
