module

public import QS.Proofs.MixedArcConeRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The angle field on the simultaneous cone is stable under differentiation when x is algebraic. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

variable {v : Place K} {I L N w G iw m f x y : K} {D : K → K} {c : Profile}

structure ClosedArc (D : K → K) (I w m f x y : K) (F : IntermediateField ℝ K) : Prop where
  mi : I ∈ F
  mw : w ∈ F
  mm : m ∈ F
  mf : f ∈ F
  mx : x ∈ F
  my : y ∈ F
  deriv : ∀ a ∈ F, D a ∈ F

namespace ClosedArc

variable {F : IntermediateField ℝ K} (r : ClosedArc D I w m f x y F)
include r

theorem mS : fS D w x y ∈ F := by
  have hg := add_mem (pow_mem r.mx 2) (pow_mem r.my 2)
  have he := add_mem hg (mul_mem r.mw (F.algebraMap_mem (4:ℝ)⁻¹))
  exact add_mem (sub_mem (mul_mem r.mx (r.deriv _ r.my)) (mul_mem r.my (r.deriv _ r.mx)))
    (mul_mem (add_mem he hg) r.my)

theorem mT {T J : K} (flow : SixStateFlow D c w iw m x y T J) : T ∈ F := by
  rw [flow.T_def]
  exact add_mem (div_mem
    (sub_mem (mul_mem r.mx (r.deriv _ r.my))
      (mul_mem r.my (add_mem (r.deriv _ r.mx) (div_mem r.mw (ofNat_mem _ 4)))))
    (add_mem (pow_mem r.mx 2) (pow_mem r.my 2))) (mul_mem (ofNat_mem _ 2) r.my)

theorem mA (c : Profile) : fa D c w m x y ∈ F :=
  add_mem (r.deriv _ r.mS) (mul_mem (F.algebraMap_mem _)
    (sub_mem (mul_mem (mul_mem r.mw r.mm) r.my) r.mx))

end ClosedArc

namespace Cone

variable (q : Cone v I L N w (x^2+y^2) m) (s : System v.D I c w iw m f x y)

include q s

theorem closed_of_angle (hx : IsAlgebraic (cube I L N m) x) :
    ClosedArc v.D I w m f x y (closure (cube I L N m)) := by
  let k := cube I L N m
  let F := closure k
  have hi : I ∈ F := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hl : L ∈ F := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hn : N ∈ F := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hm : m ∈ F := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hg : x^2+y^2 ∈ F := by
    have h := mul_mem hn (pow_mem hm 2)
    rwa [q.hN,div_mul_cancel₀ _ (pow_ne_zero _ q.hm.ne)] at h
  have hw : w ∈ F := by
    have h := mul_mem hl hg
    rwa [q.hL,div_mul_cancel₀ _ q.hg.ne] at h
  have hX : x ∈ F := in_closure.mpr hx
  have hY : y ∈ F := closure_sq (by simpa only [add_sub_cancel_left] using sub_mem hg (pow_mem hX 2))
  have hdw : v.D w ∈ F := by
    rw [s.arc.dw]; exact mul_mem (mul_mem (ofNat_mem F 2) hw) hX
  have hdg : v.D (x^2+y^2) ∈ F := by
    rw [norm_deriv v.hd s.arc]
    exact div_mem (neg_mem (mul_mem hw (add_mem hX (mul_mem (F.algebraMap_mem _) hm)))) (ofNat_mem F 2)
  have hdm : v.D m ∈ F := by
    rw [s.arc.dm,eq_inv_of_mul_eq_one_right s.arc.inv]
    exact add_mem (one_mem F) (mul_mem (mul_mem (ofNat_mem F 2) hY) (inv_mem hw))
  have hk : ∀ a ∈ k, v.D a ∈ F := by
    intro a ha
    refine v.hd.deriv_mem_of_adjoin_le (le_closure k) ?_ ha
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with h|h|h|h <;> rw [h]
    · rw [s.hC.deriv_I]; exact zero_mem F
    · rw [q.hL,v.hd.div q.hg.ne]
      exact div_mem (sub_mem (mul_mem hdw hg) (mul_mem hw hdg)) (pow_mem hg 2)
    · rw [q.hN,v.hd.div (pow_ne_zero _ q.hm.ne),v.hd.sq]
      exact div_mem (sub_mem (mul_mem hdg (pow_mem hm 2))
        (mul_mem hg (mul_mem (mul_mem (ofNat_mem F 2) hm) hdm))) (pow_mem (pow_mem hm 2) 2)
    · exact hdm
  have hcl : ∀ a ∈ F, v.D a ∈ F := fun a ha => deriv_alg v.hd (le_closure k)
    (P := fun z => z ∈ F) (zero_mem _) (fun h1 h2 => add_mem h1 h2)
      (fun h1 h2 => mul_mem h1 h2) hk ha (in_closure.mp ha)
  exact ⟨hi,hw,hm,f_mem s.arc s.he hcl hw hm hX hY,hX,hY,hcl⟩

end Cone

end
end QS.RankMixed.MixedArc
