module

public import QS.Proofs.MixedArcMediumLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Exclude the bounded x range when y has at most half the pole order of w. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

universe u
variable {K : Type u} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}


namespace Medium

variable (q : Medium v I c w iw m f x y F)
include q


open Specialize

theorem impossible : False := by
  obtain ⟨R,hR,hA,ψ,hs,hk⟩ := exists_field q.p
  letI : CharZero R := charZero_of_injective_algebraMap (algebraMap ℝ R).injective
  obtain ⟨δ,r⟩ := lift_deriv ψ hs hk
  have h : Units q.p (unitBase I m) := ⟨q.s.base_sub,q.s.place.unit⟩
  have ri : q.p.Reg I := h.reg (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hi : (r.val I)^2 = -1 := by
    rw [← r.pow ri,q.s.sys.hC.I_sq,r.neg q.p.one,r.one]
  have di : δ (r.val I) = 0 := by
    rw [← r.deriv ri,show q.p.D I = 0 from q.s.sys.hC.deriv_I,r.zero]
  obtain ⟨H,hb⟩ := q.balance r
  apply hb.impossible q.s.sys.he q.s.sys.hv r.hd hi di
  have hu : ∀ a ∈ unitBase I m, r.val a ∈ coeff (r.val I) (r.val m) := by
    intro a ha
    apply h.map r (S := {m,I}) rfl _ ha
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with h1|h1 <;> rw [h1] <;> exact IntermediateField.subset_adjoin ℝ _ (by simp)
  intro a
  obtain ⟨b,rfl⟩ := hs a
  have hr := reg q.p b
  rw [← r.eval hr]
  exact h.algebraic r hu hr q.s.hw (q.s.alg _ hr.mem)

end Medium

end
end QS.RankMixed.MixedArc
