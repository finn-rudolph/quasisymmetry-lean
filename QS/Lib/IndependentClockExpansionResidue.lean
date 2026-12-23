module

public import QS.Lib.IndependentClockExpansionSeries
import QS.Lib.MomentFieldValuationBridge
import QS.Lib.MomentFieldValuationPole
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

/-! Lift an independent family of residues to the extension. Divide a
putative relation by a coefficient of least order before specializing. -/

public section

namespace QS.ClockExclusion.Expansion

open ActiveClock ActiveClock.LogOrder MomentField MomentField.Puiseux IntermediateField
  IsLocalRing Polynomial

variable {K : Type*} [Field K] [Algebra ℝ K] {F : IntermediateField ℝ K} {z : K} {o : K → ℚ}

theorem rational (p : AtInfinity F z o) {x : K} (h : x ∈ Extension F z)
    (hx : OrdGe o x 0) : ∃ a ∈ F, Higher o (x-a) 0 := by
  by_cases hh : Higher o x 0
  · exact ⟨0,F.zero_mem,by rwa [sub_zero]⟩
  have hn := (not_or.mp hh).1
  have ho : o x = 0 := le_antisymm (le_of_not_gt (not_or.mp hh).2) (hx.resolve_left hn)
  obtain ⟨r,s,hs,rfl⟩ := exists_rep_of_mem_adjoin_insert h
  have hr : r ≠ 0 := by rintro rfl; simp at hn
  have hs' : s ≠ 0 := by rintro rfl; simp at hs
  have hbase (c : F) (hc : c ≠ 0) : o (algebraMap F K c) = 0 :=
    p.base _ c.2 (fun h => hc (Subtype.ext h))
  have ev {q : F[X]} (hq : q ≠ 0) := p.order.ord_aeval hbase p.ne p.pole hq
  rw [p.order.div (ev hr).1 hs,(ev hr).2,(ev hs').2] at ho
  have he : r.natDegree = s.natDegree := by exact_mod_cast neg_injective (sub_eq_zero.mp ho)
  let a := r.leadingCoeff/s.leadingCoeff
  have ha := div_ne_zero (leadingCoeff_ne_zero.mpr hr) (leadingCoeff_ne_zero.mpr hs')
  have hd : r.degree = (C a*s).degree := by
    rw [degree_C_mul ha,degree_eq_natDegree hr,degree_eq_natDegree hs',he]
  have hl : r.leadingCoeff = (C a*s).leadingCoeff := by
    rw [leadingCoeff_mul,leadingCoeff_C,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hs')]
  have hlt := degree_sub_lt_left hd hr hl
  refine ⟨a,a.2,?_⟩
  rw [div_sub' hs,mul_comm (aeval z s),← IntermediateField.algebraMap_apply,← aeval_C,← map_mul,← map_sub]
  by_cases ht : r-C a*s = 0
  · left; rw [ht,map_zero,zero_div]
  rw [degree_eq_natDegree ht,degree_eq_natDegree hr,he] at hlt
  have hv : (r-C a*s).natDegree < s.natDegree := by exact_mod_cast hlt
  right
  rw [p.order.div (ev ht).1 hs,(ev ht).2,(ev hs').2]
  exact sub_pos.mpr (neg_lt_neg (by exact_mod_cast hv))

variable (p : AtInfinity F z o)

theorem combination [Algebra ℝ (Out p.order)] {ι : Type*} {B : IntermediateField ℝ (Out p.order)}
    (hb : ∀ a ∈ F, ∀ b, Special p.order a b → b ∈ B)
    (v : ι → Out p.order) (hv : LinearIndependent B v)
    (y : ι → Disk p.order) (hy : ∀ i, residue _ (y i) = v i) :
    LinearIndependent (Extension F z) (fun i => (y i : K)) := by
  classical
  rw [linearIndependent_iff']
  intro s g he i hi
  by_contra hn
  let c (j : ι) := (g j : K)
  have hc : c i ≠ 0 := fun h => hn (Subtype.ext h)
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image (s.filter fun j => c j ≠ 0)
    (fun j => o (c j)) ⟨i,Finset.mem_filter.mpr ⟨hi,hc⟩⟩
  obtain ⟨hks,hkn⟩ := Finset.mem_filter.mp hk
  let d (j : ι) := c j / c k
  have hge (j : ι) (hj : j ∈ s) : OrdGe o (d j) 0 := by
    by_cases hn' : c j = 0
    · exact .inl (by simp [d,hn'])
    right
    unfold d
    rw [p.order.div hn' hkn]
    exact sub_nonneg.mpr (hmin _ (Finset.mem_filter.mpr ⟨hj,hn'⟩))
  have ht (j : ι) (hj : j ∈ s) : ∃ t : Disk p.order, (t:K) = d j ∧ residue _ t ∈ B := by
    let t : Disk p.order := ⟨d j,p.order.mem_valuationSubring.mpr (hge j hj)⟩
    have hu : Special p.order (d j) (residue _ t) := ⟨t,rfl,rfl⟩
    obtain ⟨a,ha,hh⟩ := rational p (div_mem (g j).2 (g k).2) (hge j hj)
    exact ⟨t,rfl,hb a ha _ (hu.shift (by simpa only [neg_sub] using hh.neg p.order))⟩
  choose! t ht using ht
  let b (j : ι) : B := if h : j ∈ s then ⟨residue _ (t j),(ht j h).2⟩ else 0
  have hsum : ∑ j ∈ s, t j*y j = 0 := by
    apply p.order.valuationSubring.subtype_injective
    rw [map_sum,map_zero]
    have he' : ∑ j ∈ s, c j*(y j:K) = 0 := he
    rw [← zero_div (c k),← he',Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    change (t j:K)*y j = _
    rw [(ht j hj).1]
    exact div_mul_eq_mul_div _ _ _
  have hb' : ∑ j ∈ s, b j • v j = 0 := by
    have hh := congrArg (residue (Disk p.order)) hsum
    rw [map_sum,map_zero] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro j hj
    unfold b
    rw [dite_eq_left hj,map_mul,hy]
    rfl
  have hz := linearIndependent_iff'.mp hv _ _ hb' k hks
  unfold b at hz
  rw [dite_eq_left hks] at hz
  have hk1 : t k = 1 := Subtype.ext (by rw [(ht k hks).1]; exact div_self hkn)
  have hh : residue _ (t k) = 0 := congrArg Subtype.val hz
  simp [hk1] at hh

theorem finite_residue [FiniteDimensional (Extension F z) K]
    [Algebra ℝ (Out p.order)] {B : IntermediateField ℝ (Out p.order)}
    (hb : ∀ a ∈ F, ∀ b, Special p.order a b → b ∈ B) :
    FiniteDimensional B (Out p.order) := by
  classical
  let b := Module.Free.chooseBasis B (Out p.order)
  choose y hy using fun i => (show Function.Surjective (residue (Disk p.order)) from
    residue_surjective) (b i)
  let := (combination p hb b b.linearIndependent y hy).finite
  exact Module.Finite.of_basis b

end QS.ClockExclusion.Expansion
