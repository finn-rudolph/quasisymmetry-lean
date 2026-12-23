module

public import QS.Proofs.MixedArcLine
public import QS.Proofs.MixedArcTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Two charts for the pole. The orders agree on the algebraic coefficients. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y B R U : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d r : ℚ}

open QS.MomentField.Puiseux


structure LineAt (v : Place K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) (B R U : K) : Prop where
  s : Line v.D I c w iw m f x y F B R
  pp : PairPlace v I U w
  hu : U=x ∨ U=x/w^2

namespace Line

variable (s : Line D I c w iw m f x y F B R)
include s


theorem charts (hu : U=x ∨ U=x/w^2) :
    Transcendental (IntermediateField.adjoin ℝ ({I} : Set K)) U ∧
    Transcendental (unitBase I U) w := by
  have hU : Transcendental (closure (coeff I w)) U := by
    rcases hu with h|h <;> rw [h]
    exacts [s.tx,s.tz]
  have hmt : U ∉ acl {w,I} := by
    rw [Set.pair_comm]
    exact fun he => hU (isAlgebraic_of_le (le_closure _) ((mem_acl _ _).mp he))
  have hw : w ∉ acl {U,I} := outside (fun he => s.sys.trans_w ((mem_acl _ _).mp he)) hmt
  exact ⟨fun he => hmt (acl_mono (by simp) ((mem_acl _ _).mpr he)),
    fun he => hw ((mem_acl _ _).mpr he)⟩

theorem at_order (hu : U=x ∨ U=x/w^2)
    (o : K → ℚ) (ho : IsOrder o) (hk : ∀ a ∈ unitBase I U, a ≠ 0 → o a = 0)
    (how : o w = -1) :
    ∃ v : Place K, v.ord = o ∧ LineAt v I c w iw m f x y F B R U := by
  have hI : IntermediateField.adjoin ℝ ({I} : Set K) ≤ unitBase I U := by
    apply IntermediateField.adjoin.mono
    simp
  let v := constantsPlace s.sys.hC.deriv s.sys.hC.deriv_I o ho (fun a ha => hk a (hI ha))
  obtain ⟨ht,htw⟩ := s.charts hu
  exact ⟨v,rfl,s,⟨s.sys.hC.deriv_I,ht,htw,hk,htw.ne_zero,how⟩,hu⟩

theorem at_pole : ∃ v : Place K, LineAt v I c w iw m f x y F B R (x/w^2) := by
  have hu : x/w^2=x ∨ x/w^2=x/w^2 := .inr rfl
  obtain ⟨o,ho,hk,how⟩ := exists_order_pole (s.charts hu).2
  obtain ⟨v,-,h⟩ := s.at_order hu o ho hk how
  exact ⟨v,h⟩

end Line

namespace LineAt

variable (z : LineAt v I c w iw m f x y F B R U)
include z


theorem hw : v.Exact w (-1) := z.pp.pole

theorem hiw : v.Exact iw 1 := by
  rw [eq_inv_of_mul_eq_one_right z.s.sys.arc.inv]
  simpa using z.hw.inv

theorem miw : iw ∈ F := by
  rw [eq_inv_of_mul_eq_one_right z.s.sys.arc.inv]
  exact inv_mem z.s.field.mw

theorem unit : v.Exact U 0 :=
  ⟨z.pp.hG.ne_zero,z.pp.unit _ (IntermediateField.subset_adjoin ℝ _ (by simp)) z.pp.hG.ne_zero⟩

theorem shift (hx : v.Bound x d) (hu : v.Bound (v.D U) d)
    {a : K} {q : ℚ} (ma : a ∈ F) (ha : v.Bound a q) : v.Bound (v.D a) (q+d) := by
  have hz : v.D w = (2*x)*w := by rw [z.s.sys.arc.dw]; ring
  exact z.pp.rate (z.s.pair_alg z.hu _ ma) hz hu (((v.num 2).bound.mul hx).mono (by linarith)) ha

theorem shiftS (hx : v.Bound x d) (hu : v.Bound (v.D U) d)
    {a : K} {q : ℚ} (ma : a ∈ F) (ha : v.Small a q) : v.Small (v.D a) (q+d) := by
  obtain ⟨l,hl,hl'⟩ := ha.strong
  exact (z.shift hx hu ma hl').small (by linarith)

end LineAt

namespace LineAt

variable (z : LineAt v I c w iw m f x y F B R (x/w^2))
include z

theorem move (hb : v.Exact B 0) :
    ∃ u : Place K, LineAt u I c w iw m f x y F B R x ∧ u.Exact B 0 := by
  obtain ⟨o,ho,hk,he⟩ := transfer z.s.mi z.s.tx z.s.tz v.ho z.pp.unit
  obtain ⟨u,hou,h⟩ := z.s.at_order (.inl rfl) o ho hk
    ((he _ z.s.mw z.hw.ne).trans z.hw.ord_eq)
  exact ⟨u,h,hb.ne,by rw [hou,he _ z.s.mb hb.ne,hb.ord_eq]⟩

theorem xp : v.Exact x (-2) := by
  have h := z.unit.mul (z.hw.pow 2)
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 z.hw.ne)] at h
  convert h using 1
  norm_num

theorem du (hx : v.Bound (v.D x) (-4)) : v.Bound (v.D (x/w^2)) (-2) := by
  rw [v.hd.div (pow_ne_zero 2 z.hw.ne),v.hd.sq,z.s.sys.arc.dw]
  have h := z.xp.bound
  have h1 := z.hw.bound
  exact (((hx.mul (h1.pow 2)).sub
    ((h.mul (((v.num 2).bound.mul h1).mul (((v.num 2).bound.mul h1).mul h))).mono
      (by norm_num))).div ((z.hw.pow 2).pow 2)).mono (by norm_num)

end LineAt

end
end QS.RankMixed.MixedArc
