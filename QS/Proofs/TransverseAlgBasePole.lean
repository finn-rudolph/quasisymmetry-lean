module

public import QS.Proofs.TransverseAlgCurve
public import QS.Proofs.MixedArcConeRate
public import QS.Proofs.MixedArcReduceAlg
import QS.Lib.MomentFieldCoefData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Choose a pole of p over the curvature. Use a uniform scale W with order −1. For independent X
use a pole where X is an additional unit. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

namespace Boundary

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt Equal

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
open QS.MomentField.Puiseux
variable {v : QS.MixedArc.Place F} {z : Jet F} {J W : F} {m : ℚ}


def ambient (z : Jet F) (J : F) := closure (cube J z.K z.X z.p)

def ratio (z : Jet F) (W : F) (u : F) := z.D u/W

theorem ratio_der (h : Flow z) (W : F) : IsRealDeriv (ratio z W) where
  add x y := by simp only [ratio,h.der.add,add_div]
  mul x y := by simp only [ratio,h.der.mul,div_eq_mul_inv]; ring
  const c := by rw [ratio,h.der.const,zero_div]

theorem ratio_constants (h : IsComplexConstants z.D J) (n : W ≠ 0)
    (e : v.D = ratio z W) : IsComplexConstants v.D J where
  deriv := v.hd
  I_sq := h.I_sq
  deriv_I := v.hd.deriv_eq_zero_of_sq_eq_neg_one h.I_sq
  const f hf := h.const f ((div_eq_zero_iff.mp (e ▸ hf : ratio z W f = 0)).resolve_right n)

theorem triple (hk : Transcendental (IntermediateField.adjoin ℝ ({J} : Set F)) z.K)
    (hx : Transcendental (z.base J) z.X)
    (hp : Transcendental (base J z.K z.X) z.p) :
    Triple J z.K z.X z.p := by
  have a : z.K ∉ acl {J} := fun q => hk ((mem_acl _ _).mp q)
  have b : z.X ∉ acl {z.K,J} := by
    rw [Set.pair_comm]
    exact fun q => hx ((mem_acl _ _).mp q)
  have t : z.p ∉ acl {z.X,z.K,J} := by
    rw [show ({z.X,z.K,J} : Set F) = {J,z.K,z.X} by ext; simp; tauto]
    exact fun q => hp ((mem_acl _ _).mp q)
  refine ⟨?_,outside b t,t⟩
  rw [Set.insert_comm]
  apply outside (outside a b)
  rwa [Set.insert_comm z.K z.X]

theorem pair_eq (J K t : F) : pairBase J K t = IntermediateField.adjoin ℝ ({t,K,J} : Set F) := by
  rw [pairBase,unitBase,IntermediateField.adjoin_insert_adjoin]

theorem ambient_pair (w t : F) (mt : t ∈ acl {w,z.K,J}) (mw : w ∈ ({z.p,z.X} : Set F))
    (cover : ({z.p,z.X} : Set F) ⊆ {w,t}) :
    ambient z J ≤ closure (pairBase J z.K w) := by
  rw [pair_eq]
  intro c hc
  apply in_closure.mpr
  apply (mem_acl _ _).mp
  refine acl_subset_of_subset (s := {J,z.K,z.X,z.p}) ?_ ((mem_acl _ _).mpr (in_closure.mp hc))
  intro x hx
  have a (u) (hu : u ∈ ({z.p,z.X} : Set F)) : u ∈ acl {w,z.K,J} := by
    rcases Set.mem_insert_iff.mp (cover hu) with rfl|h
    · exact subset_acl _ (by simp)
    rwa [Set.mem_singleton_iff.mp h]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact subset_acl _ (by simp)
  · exact subset_acl _ (by simp)
  · exact a _ (by simp)
  · exact a _ (by simp)

structure BasePole (v : QS.MixedArc.Place F) (z : Jet F) (J W : F) (m : ℚ) : Prop where
  state : Correct z
  moving : z.D z.K ≠ 0
  cc : IsComplexConstants z.D J
  mg : z.G ∈ curve J z.K
  reg : 4*z.euler z.G+2*z.K ≠ 0
  cd : v.D = ratio z W
  units : ∀ c ∈ z.base J, c ≠ 0 → v.ord c = 0
  big : v.Exact W (-1)
  pole : v.Exact z.p (-m)
  pos : 0 < m
  tilt : v.Bound z.X (-1)
  chart : (W = z.p ∧ (PairPlace v J z.K z.p ∧
      ambient z J ≤ closure (pairBase J z.K z.p) ∨
      Triple J z.K z.X z.p ∧ ∀ c ∈ base J z.K z.X, c ≠ 0 → v.ord c = 0)) ∨
    (W = z.X ∧ m < 1 ∧ PairPlace v J z.K z.X ∧
      ambient z J ≤ closure (pairBase J z.K z.X))


theorem base_pole (h : Correct z) (hk : z.D z.K ≠ 0) (cc : IsComplexConstants z.D J)
    (hg : z.G ∈ curve J z.K) (ha : 4*z.euler z.G+2*z.K ≠ 0)
    (hp : Transcendental (z.base J) z.p) (hx : Transcendental (z.base J) z.X) :
    ∃ v W m, BasePole v z J W m := by
  have hj := cc.I_sq
  have ht : Transcendental (IntermediateField.adjoin ℝ ({J} : Set F)) z.K :=
    h.der.transcendental_of_deriv_ne_zero (fun _ e =>
      h.der.eq_zero_of_mem_adjoin (fun a ma => by
        rw [Set.mem_singleton_iff.mp ma,cc.deriv_I]) e) hk
  have hi : IntermediateField.adjoin ℝ ({J} : Set F) ≤ z.base J :=
    IntermediateField.adjoin.mono _ _ _ (by simp [Jet.base])
  have di (w : F) := (ratio_der h.toFlow w).deriv_eq_zero_of_sq_eq_neg_one hj
  by_cases dep : IsAlgebraic (base J z.K z.X) z.p
  · obtain ⟨o,ho,hu,op⟩ := exists_order_pole hp
    let v := constantsPlace (ratio_der h.toFlow z.p) (di z.p) o ho (fun _ ma => hu _ (hi ma))
    have pp : v.Exact z.p (-1) := ⟨hp.ne_zero,op⟩
    have mp : z.p ∈ acl {z.X,z.K,J} := by
      rw [show ({z.X,z.K,J} : Set F) = {J,z.K,z.X} by ext; simp; tauto]
      exact (mem_acl _ _).mpr dep
    rcases v.cases_bound z.X (-1) with b|⟨n,t,l⟩
    · have u : PairPlace v J z.K z.p := by
        rw [← base_eq] at hp hu
        exact ⟨di _,ht,hp,hu,pp⟩
      have mx : z.X ∈ acl {z.p,z.K,J} :=
        acl_exchange mp (fun f => hp (by rw [← base_eq]; exact (mem_acl _ _).mp f))
      exact ⟨v,z.p,1,h,hk,cc,hg,ha,rfl,hu,pp,pp,by norm_num,b,
        .inl ⟨rfl,.inl ⟨u,ambient_pair z.p z.X mx (by simp) (by simp)⟩⟩⟩
    let c := -1/n
    have pc : 0 < c := div_pos_of_neg_of_neg (by norm_num) (by linarith)
    have nc : n ≠ 0 := by linarith
    have lc : c < 1 := (div_lt_iff_of_neg (by linarith : n < 0)).mpr (by linarith)
    let w := constantsPlace (ratio_der h.toFlow z.X) (di z.X) _
      (CoefSeries.isOrder_scale ho pc) (fun a ma e => by rw [hu a (hi ma) e,mul_zero])
    have ux : ∀ a ∈ z.base J, a ≠ 0 → w.ord a = 0 := by
      intro a ma e
      change c*o a = 0
      rw [hu a ma e,mul_zero]
    have ex : w.Exact z.X (-1) := by
      refine ⟨t.ne,?_⟩
      change c*o z.X = -1
      rw [show o z.X = n from t.ord_eq,div_mul_cancel₀ _ nc]
    have ep : w.Exact z.p (-c) := by
      refine ⟨hp.ne_zero,?_⟩
      change c*o z.p = -c
      rw [op,mul_neg_one]
    have u : PairPlace w J z.K z.X := by
      rw [← base_eq] at hx ux
      exact ⟨di _,ht,hx,ux,ex⟩
    exact ⟨w,z.X,c,h,hk,cc,hg,ha,rfl,ux,ex,ep,pc,ex.bound,
      .inr ⟨rfl,lc,u,ambient_pair z.X z.p mp (by simp) (by rw [Set.pair_comm z.X z.p])⟩⟩
  obtain ⟨o,ho,hu,op⟩ := exists_order_pole (show Transcendental (base J z.K z.X) z.p from dep)
  have u : z.base J ≤ base J z.K z.X := by
    apply IntermediateField.adjoin.mono
    intro a e
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at *
    tauto
  let v := constantsPlace (ratio_der h.toFlow z.p) (di z.p) o ho
    (fun _ ma => hu _ (u (hi ma)))
  have pp : v.Exact z.p (-1) := ⟨hp.ne_zero,op⟩
  have x : v.Exact z.X 0 :=
    ⟨hx.ne_zero,hu _ (IntermediateField.subset_adjoin ℝ _ (by simp)) hx.ne_zero⟩
  exact ⟨v,z.p,1,h,hk,cc,hg,ha,rfl,fun _ ma => hu _ (u ma),pp,pp,by norm_num,
    x.bound.mono (by norm_num),.inl ⟨rfl,.inr ⟨triple ht hx dep,hu⟩⟩⟩

end Boundary

end

end QS.RankTransverse.V
