module

public import QS.Proofs.MixedArcLog
public import QS.Proofs.MixedArcProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! On the independent surface replace G by m as a coordinate, and take w large. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}


open QS.MomentField.Puiseux

structure Generic (v : Place K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) : Prop where
  sys : System v.D I c w iw m f x y
  field : ClosedArc v.D I w m f x y F
  place : PairPlace v I m w
  alg : ∀ a ∈ F, IsAlgebraic (pairBase I m w) a
  fg : ∃ S : Set K, S.Finite ∧ F = IntermediateField.adjoin ℝ S

theorem generic_place (s : System D I c w iw m f x y) (h : ClosedArc D I w m f x y F)
    (ha : ∀ a ∈ F, IsAlgebraic (base I w (x^2+y^2)) a)
    (hfg : ∃ S : Set K, S.Finite ∧ F = IntermediateField.adjoin ℝ S)
    (hm : Transcendental (coeff I w) m) :
    ∃ v : Place K, v.D = D ∧ Generic v I c w iw m f x y F := by
  have hmt : m ∉ acl {w,I} := by
    rw [Set.pair_comm]
    exact fun he => hm ((mem_acl _ _).mp he)
  have ht : Transcendental (IntermediateField.adjoin ℝ ({I} : Set K)) m :=
    fun he => hmt (acl_mono (by simp) ((mem_acl _ _).mpr he))
  have hw : w ∉ acl {m,I} := outside (fun he => s.trans_w ((mem_acl _ _).mp he)) hmt
  have htw : Transcendental (unitBase I m) w := fun he => hw ((mem_acl _ _).mpr he)
  obtain ⟨o,ho,hk,hi⟩ := exists_order_pole htw
  have hI : IntermediateField.adjoin ℝ ({I} : Set K) ≤ unitBase I m := by
    apply IntermediateField.adjoin.mono
    simp
  let v := constantsPlace s.hC.deriv s.hC.deriv_I o ho (fun a ha => hk a (hI ha))
  refine ⟨v,rfl,s,h,⟨s.hC.deriv_I,ht,htw,hk,htw.ne_zero,hi⟩,?_,hfg⟩
  have hm' : m ∈ acl (insert (x^2+y^2) ({I,w} : Set K)) := by
    rw [show insert (x^2+y^2) ({I,w} : Set K) = {I,w,x^2+y^2} by ext; simp; tauto]
    exact (mem_acl _ _).mpr (ha _ h.mm)
  have hg := acl_exchange hm' (fun he => hm ((mem_acl _ _).mp he))
  have hle : ({m,I,w} : Set K) ⊆ insert w (unitBase I m : Set K) := by
    intro a ham
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ham
    rcases ham with h1|h1|h1 <;> rw [h1]
    · exact .inr (IntermediateField.subset_adjoin ℝ _ (by simp))
    · exact .inr (IntermediateField.subset_adjoin ℝ _ (by simp))
    · exact .inl rfl
  intro a ham
  apply (mem_acl _ _).mp
  refine acl_mono hle (acl_subset_of_subset ?_ ((mem_acl _ _).mpr (ha _ ham)))
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with h1|h1|h1 <;> rw [h1]
  · exact subset_acl _ (by simp)
  · exact subset_acl _ (by simp)
  · exact hg

namespace Generic

variable (s : Generic v I c w iw m f x y F)
include s

theorem hw : v.Exact w (-1) := s.place.pole
theorem miw : iw ∈ F := by rw [eq_inv_of_mul_eq_one_right s.sys.arc.inv]; exact inv_mem s.field.mw
theorem hiw : v.Exact iw 1 := by
  rw [eq_inv_of_mul_eq_one_right s.sys.arc.inv]
  simpa using s.hw.inv
theorem hm : v.Exact m 0 :=
  ⟨s.place.hG.ne_zero,s.place.unit _ (IntermediateField.subset_adjoin ℝ _ (by simp)) s.place.hG.ne_zero⟩
theorem base_sub : unitBase I m ≤ F := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro a ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with h1|h1 <;> rw [h1]
  exacts [s.field.mm,s.field.mi]

theorem shift (hx : v.Bound x d) (hm : v.Bound (v.D m) d)
    {a : K} {r : ℚ} (ma : a ∈ F) (ha : v.Bound a r) : v.Bound (v.D a) (r+d) := by
  have hz : v.D w = (2*x)*w := by rw [s.sys.arc.dw]; ring
  exact s.place.rate (s.alg _ ma) hz hm (((v.num 2).bound.mul hx).mono (by linarith)) ha

end Generic

end
end QS.RankMixed.MixedArc
