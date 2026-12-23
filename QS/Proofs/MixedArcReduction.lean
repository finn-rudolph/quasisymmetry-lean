module

public import QS.Proofs.MixedArcAffine
import QS.Proofs.MixedArcCurve
import QS.Proofs.MixedArcDependent
import QS.Proofs.MomentFieldChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Dimension reduction for the moving equations of `BinormalMixedRigidity`.
Work in the differential field, and apply the result at a single Taylor center. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

structure System (D : K → K) (I : K) (c : Profile) (w iw m f x y : K) : Prop where
  hC : IsComplexConstants D I
  arc : IsMovingArc D c w iw m f x y
  hL : c.InL
  he : c.e ≠ 0
  hx : x ≠ 0
  hG : x^2 + y^2 ≠ 0

variable {D : K → K} {I w iw m f x y : K} {c : Profile}

namespace System

variable (s : System D I c w iw m f x y)

include s

theorem hv : 0 < c.higher 0 4 :=
  (div_pos (sq_pos_of_ne_zero s.he) (by norm_num : (0:ℝ) < 8)).trans_le s.hL.2.2.2.1

theorem hw : w ≠ 0 := left_ne_zero_of_mul_eq_one s.arc.inv

theorem trans_w : Transcendental (IntermediateField.adjoin ℝ ({I} : Set K)) w := by
  intro h
  have h0 := s.hC.deriv_eq_zero_of_isAlgebraic h
  rw [s.arc.dw] at h0
  exact mul_ne_zero (mul_ne_zero two_ne_zero s.hw) s.hx h0

theorem norm_trans : Transcendental (coeff I w) (x^2 + y^2) := by
  intro hg
  obtain ⟨hm,hx,hy⟩ := dependent s.hC s.arc s.he s.hx s.hG hg
  exact no_curve s.hC s.arc s.he s.hv s.hx hm hx hy

theorem flow : ∃ T J, SixStateFlow D c w iw m x y T J :=
  s.arc.flow s.hC.deriv.add s.hC.deriv.mul s.hC.deriv.const s.hG

/-- If m is algebraic over the base, all six states and f live in a finite
differential extension. This implication does not require separating real
and complex affine lines. -/
theorem surface_field (hm : IsAlgebraic (base I w (x^2+y^2)) m) :
    ∃ L : IntermediateField ℝ K, (∃ S : Set K, S.Finite ∧ L = IntermediateField.adjoin ℝ S) ∧
      I ∈ L ∧ w ∈ L ∧ m ∈ L ∧ x ∈ L ∧ y ∈ L ∧ f ∈ L ∧
      (∀ a ∈ L, D a ∈ L) ∧ ∀ a ∈ L, IsAlgebraic (base I w (x^2+y^2)) a := by
  obtain ⟨hxa,hya⟩ := affine_of_m s.hC s.arc s.hG hm
  let L := IntermediateField.adjoin ℝ ({I,w,m,x,y} : Set K)
  let k := base I w (x^2+y^2)
  have hi : I ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hw : w ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmL : m ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hx : x ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hy : y ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hkl : k ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h|h|h <;> rw [h]
    exacts [hi,hw,add_mem (pow_mem hx 2) (pow_mem hy 2)]
  have hk : ∀ z ∈ k, D z ∈ L := by
    intro z hz
    refine s.hC.deriv.deriv_mem_of_adjoin_le hkl ?_ hz
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with h|h|h <;> rw [h]
    · rw [s.hC.deriv_I]; exact zero_mem _
    · rw [s.arc.dw]; exact mul_mem (mul_mem (ofNat_mem _ 2) hw) hx
    · rw [norm_deriv s.hC.deriv s.arc]
      exact div_mem (neg_mem (mul_mem hw (add_mem hx (mul_mem (L.algebraMap_mem _) hmL))))
        (ofNat_mem _ 2)
  have hla : L ≤ closure k := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h|h|h|h|h <;> rw [h]
    · exact le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
    · exact le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
    exacts [in_closure.mpr hm, in_closure.mpr hxa, in_closure.mpr hya]
  have alg : ∀ a ∈ L, IsAlgebraic k a := fun a ha => in_closure.mp (hla ha)
  have hcl : ∀ a ∈ L, D a ∈ L := fun a ha => deriv_alg s.hC.deriv hkl
    (P := fun z => z ∈ L) (zero_mem _) (fun h1 h2 => add_mem h1 h2)
      (fun h1 h2 => mul_mem h1 h2) hk ha (alg a ha)
  exact ⟨L, ⟨{I,w,m,x,y}, by simp, rfl⟩, hi, hw, hmL, hx, hy, f_mem s.arc s.he hcl hw hmL hx hy,
    hcl, alg⟩

end System

/-- Any field proof of the exclusion applies to the real formal system. -/
theorem formal_of_field
    (exclude : ∀ (D : LaurentSeries ℂ → LaurentSeries ℂ) (I : LaurentSeries ℂ) (c : Profile)
      (w iw m f x y : LaurentSeries ℂ), System D I c w iw m f x y → False) :
    FormalMovingArc := by
  intro c hL he w iw m f x y h hw hx
  obtain ⟨h',-,hx',hG⟩ := movingArc_laurent h hw hx
  exact exclude _ _ c _ _ _ _ _ _ ⟨QS.PeriodicMoment.laurent_isComplexConstants, h',
    hL, he, hx', hG⟩

end
end QS.RankMixed.MixedArc
