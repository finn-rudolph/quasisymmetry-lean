module

public import QS.Lib.MomentFieldPuiseuxPlace
public import QS.Lib.MomentFieldPuiseuxBound
public import QS.Lib.MixedArcGerm
public import QS.Proofs.MixedArcReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Derivative estimates with two independent coordinates. One is a pole and the other has transcendental residue. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

open QS.MomentField QS.MomentField.Puiseux

variable {v : Place K} {I G z a : K}

def unitBase (I G : K) := IntermediateField.adjoin ℝ ({G,I} : Set K)
def pairBase (I G z : K) := IntermediateField.adjoin ℝ (insert z (unitBase I G : Set K))
def pairTower (I G z a : K) :=
  IntermediateField.adjoin ℝ (insert a (insert z (unitBase I G : Set K)))

theorem unit_sub : unitBase I G ≤ pairBase I G z := by
  intro y hy
  exact IntermediateField.subset_adjoin ℝ _ (Set.mem_insert_of_mem _ hy)

theorem pair_sub : pairBase I G z ≤ pairTower I G z a :=
  IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)

structure PairPlace (v : Place K) (I G z : K) : Prop where
  hI : v.D I = 0
  hG : Transcendental (IntermediateField.adjoin ℝ ({I} : Set K)) G
  hz : Transcendental (unitBase I G) z
  unit : ∀ c ∈ unitBase I G, c ≠ 0 → v.ord c = 0
  pole : v.Exact z (-1)

namespace PairPlace

variable (h : PairPlace v I G z) (ha : IsAlgebraic (pairBase I G z) a)

include h ha

theorem deriv (μ ν : K) (hm : μ ∈ unitBase I G) (hn : ν ∈ unitBase I G) :
    ∃ d : K → K, IsDerivOn (pairTower I G z a) d ∧
      d I = 0 ∧ d G = μ ∧ d z = ν*z ∧ v.Bound (d a) (v.ord a) := by
  let k := unitBase I G
  have mg : G ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have mz : z ∈ pairBase I G z := IntermediateField.subset_adjoin ℝ _ (by simp)
  have ma : a ∈ pairTower I G z a := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hm' : μ ∈ IntermediateField.adjoin ℝ (insert G
      (IntermediateField.adjoin ℝ ({I} : Set K) : Set K)) := by
    rw [IntermediateField.adjoin_insert_adjoin]
    exact hm
  obtain ⟨d₁,hd₁,di,dg⟩ := exists_derivOn_adjoin_transcendental
    (isDerivOn_zero _) h.hG hm'
  rw [IntermediateField.adjoin_insert_adjoin] at hd₁
  have ht : IsDerivOn k d₁ := hd₁
  obtain ⟨d₂,hd₂,hd₂k,dz⟩ := exists_derivOn_adjoin_transcendental ht h.hz
    (mul_mem (unit_sub hn) mz)
  obtain ⟨d,hd,hdp⟩ := exists_derivOn_adjoin_algebraic hd₂ ha
  rw [IntermediateField.adjoin_insert_adjoin] at hd
  have hdG : d G = μ := by rw [hdp _ (unit_sub mg),hd₂k _ mg,dg]
  have hdI : d I = 0 := by
    have mi : I ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
    rw [hdp _ (unit_sub mi),hd₂k _ mi,di _ (IntermediateField.subset_adjoin ℝ _ (by simp))]
  have hdz : d z = ν*z := by rw [hdp _ mz,dz]
  have hdk : ∀ y ∈ k, d y ∈ k := by
    intro y hy
    rw [hdp _ (unit_sub hy),hd₂k _ hy]
    exact ht.mem y hy
  refine ⟨d,hd,hdI,hdG,hdz,?_⟩
  by_cases he : a = 0
  · rw [he,hd.zero]; exact v.zero _
  exact ordGe_derivOn_of_isAlgebraic ha v.ho h.unit h.pole.ord_eq h.pole.ne hd hdk hn hdz a ma he

theorem split {q : K} (hz : v.D z = q*z) :
    ∃ b c, v.Bound b (v.ord a) ∧ v.Bound c (v.ord a) ∧ v.D a = v.D G*b+q*c := by
  obtain ⟨d,hd,di,dg,dz,db⟩ := h.deriv ha 1 0 (one_mem _) (zero_mem _)
  obtain ⟨e,he,ei,eg,ez,eb⟩ := h.deriv ha 0 1 (zero_mem _) (one_mem _)
  set δ := fun f => v.D f - (v.D G*d f + q*e f)
  have hδ : IsDerivInto (pairTower I G z a) δ := by
    refine ⟨fun y hy x hx => ?_,fun y hy x hx => ?_,fun c => ?_⟩
    · simp only [δ,v.hd.add,hd.add y hy x hx,he.add y hy x hx]; ring
    · simp only [δ,v.hd.mul,hd.mul y hy x hx,he.mul y hy x hx]; ring
    · simp only [δ,v.hd.const,hd.const,he.const]; ring
  have hb : pairBase I G z ≤ pairTower I G z a := pair_sub
  have hk : ∀ b ∈ unitBase I G, δ b = 0 := by
    intro b hB
    apply hδ.eq_zero_of_mem_adjoin (unit_sub.trans hb) _ hB
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with h1|h1 <;> rw [h1]
    · simp only [δ,dg,eg]; ring
    · simp only [δ,h.hI,di,ei]; ring
  have hp : ∀ b ∈ pairBase I G z, δ b = 0 := by
    intro b hB
    apply hδ.eq_zero_of_mem_adjoin hb _ hB
    intro t ht
    rcases ht with rfl|ht
    · simp only [δ,hz,dz,ez]; ring
    · exact hk _ ht
  refine ⟨d a,e a,db,eb,sub_eq_zero.mp ?_⟩
  exact hδ.eq_zero_of_isAlgebraic hb hp (IntermediateField.subset_adjoin ℝ _ (by simp)) ha

theorem rate {q : K} (hz : v.D z = q*z) {n d : ℚ} (hg : v.Bound (v.D G) d)
    (hq : v.Bound q d) (hb : v.Bound a n) : v.Bound (v.D a) (n+d) := by
  by_cases h0 : a = 0
  · rw [h0,v.hd.zero]; exact v.zero _
  obtain ⟨b,c,hb',hc,he⟩ := h.split ha hz
  have := (v.exact_ord h0).le hb
  rw [he]
  exact ((hg.mul hb').add (hq.mul hc)).mono (by linarith)

end PairPlace

end
end QS.RankMixed.MixedArc
