module

public import QS.Proofs.RankMixedFormal
public import QS.Lib.MomentFieldAlgebraic
public import QS.Lib.MomentFieldPlace
public import QS.Lib.MixedArcOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Reduction of the algebraic curve case to a local power rule at a pole of w.
Only m, x and y have to be algebraic over ℂ(w). Implicit differentiation
takes care of all derivatives. The coefficient -6we then gives f. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

variable {D : K → K} {I w iw m f x y : K} {c : Profile}

open Polynomial in
/-- A linear constraint on derivatives of elements of k propagates to algebraic
elements lying in L, if the constraint is closed under multiplication by L. -/
theorem deriv_alg {k L : IntermediateField ℝ K} (hD : IsRealDeriv D)
    (hkl : k ≤ L) {P : K → Prop} (hz : P 0)
    (ha : ∀ {a b}, P a → P b → P (a+b))
    (hm : ∀ {a b}, P a → b ∈ L → P (a*b))
    (hd : ∀ a ∈ k, P (D a)) {z : K} (hzL : z ∈ L) (h : IsAlgebraic k z) : P (D z) := by
  let p := minpoly k z
  have hp : p.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible h.isIntegral)
  have hp0 : aeval z p = 0 := minpoly.aeval _ _
  have hn := hp.aeval_derivative_ne_zero hp0
  have hev : ∀ q : k[X], aeval z q ∈ L := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial i b =>
      rw [aeval_monomial, IntermediateField.algebraMap_apply]
      exact mul_mem (hkl b.2) (pow_mem hzL i)
  have hsum : P (p.sum (fun i b => D (b:K) * z^i)) := by
    rw [Polynomial.sum]
    generalize p.support = s
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert a s has ih =>
      rw [Finset.sum_insert has]
      exact ha (hm (hd _ (p.coeff a).2) (pow_mem hzL a)) ih
  have e := hD.aeval_eq p z
  rw [hp0, hD.zero] at e
  convert hm hsum (neg_mem (inv_mem (hev (derivative p)))) using 1
  field_simp
  linear_combination -e

theorem deriv_field {L : IntermediateField ℝ K} (hC : IsComplexConstants D I)
    (hi : I ∈ L) (hw : w ∈ L) (hdw : D w ∈ L)
    (halg : ∀ a ∈ L, IsAlgebraic (IntermediateField.adjoin ℝ ({I,w} : Set K)) a) :
    ∀ a ∈ L, D a ∈ L := by
  let k := IntermediateField.adjoin ℝ ({I,w} : Set K)
  have hkl : k ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    exacts [hi, hw]
  have hk : ∀ a ∈ k, D a ∈ L := by
    intro a ha
    refine hC.deriv.deriv_mem_of_adjoin_le hkl ?_ ha
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · rw [hC.deriv_I]; exact zero_mem _
    · exact hdw
  exact fun a ha => deriv_alg hC.deriv hkl (P := fun z => z ∈ L) (zero_mem _)
    (fun h1 h2 => add_mem h1 h2) (fun h1 h2 => mul_mem h1 h2) hk ha (halg a ha)

-- Compare the two evaluations of the full affine row.
set_option maxHeartbeats 1500000 in
/-- The pivot in R₃₁ is the *only* term involving f. -/
theorem solve_f (h : IsMovingArc D c w iw m f x y) (he : c.e ≠ 0) :
    f = Data.r31 c w iw m 0 (fun i => D^[i] x) (fun i => D^[i] y) /
      (6 * algebraMap ℝ K c.e * w) := by
  have h₀ : w ≠ 0 := left_ne_zero_of_mul_eq_one h.inv
  have h₁ := (map_ne_zero_iff _ (algebraMap ℝ K).injective).mpr he
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num : (6:K) ≠ 0) h₁) h₀)).2
  have hr := h.r31
  -- Only the mixed pivot −6ew multiplies the free coefficient.
  simp only [Data.r31, map_mul, map_neg, map_ofNat] at hr ⊢
  linear_combination -hr

theorem f_mem {L : IntermediateField ℝ K} (h : IsMovingArc D c w iw m f x y) (he : c.e ≠ 0)
    (hcl : ∀ a ∈ L, D a ∈ L) (hw : w ∈ L) (hm : m ∈ L) (hx : x ∈ L) (hy : y ∈ L) :
    f ∈ L := by
  have hiw : iw ∈ L := by rw [eq_inv_of_mul_eq_one_right h.inv]; exact inv_mem hw
  have hj : ∀ z ∈ L, ∀ i : ℕ, D^[i] z ∈ L := by
    intro z hz i
    induction i with
    | zero => exact hz
    | succ i ih => rw [Function.iterate_succ_apply']; exact hcl _ ih
  rw [solve_f h he]
  refine div_mem ?_ (mul_mem (mul_mem (ofNat_mem _ 6) (L.algebraMap_mem _)) hw)
  let X : ℕ → L := fun i => ⟨_, hj x hx i⟩
  let Y : ℕ → L := fun i => ⟨_, hj y hy i⟩
  have hrow := Data.r31_map L.val c ⟨_, hw⟩ ⟨_, hiw⟩ ⟨_, hm⟩ 0 X Y
  rw [map_zero] at hrow
  exact hrow ▸ (Data.r31 c (⟨_, hw⟩ : L) ⟨_, hiw⟩ ⟨_, hm⟩ 0 X Y).2

/-- Algebraicity of the three state coordinates gives a differential function
field containing all the jets and f. -/
theorem curve_field (hC : IsComplexConstants D I)
    (h : IsMovingArc D c w iw m f x y) (he : c.e ≠ 0)
    (hm : IsAlgebraic (IntermediateField.adjoin ℝ ({I,w} : Set K)) m)
    (hx : IsAlgebraic (IntermediateField.adjoin ℝ ({I,w} : Set K)) x)
    (hy : IsAlgebraic (IntermediateField.adjoin ℝ ({I,w} : Set K)) y) :
    ∃ L : IntermediateField ℝ K, (∃ S : Set K, S.Finite ∧ L = IntermediateField.adjoin ℝ S) ∧
      I ∈ L ∧ w ∈ L ∧ m ∈ L ∧ x ∈ L ∧ y ∈ L ∧ f ∈ L ∧ (∀ a ∈ L, D a ∈ L) ∧
      ∀ a ∈ L, IsAlgebraic (IntermediateField.adjoin ℝ ({I,w} : Set K)) a := by
  let L := IntermediateField.adjoin ℝ ({I,w,m,x,y} : Set K)
  let k := IntermediateField.adjoin ℝ ({I,w} : Set K)
  let A := (algebraicClosure k K).restrictScalars ℝ
  have ha : ∀ a, a ∈ A ↔ IsAlgebraic k a := fun _ =>
    (IntermediateField.mem_restrictScalars ℝ).trans mem_algebraicClosure_iff
  have hIA : I ∈ A := (ha _).mpr
    (isAlgebraic_algebraMap (⟨I, IntermediateField.subset_adjoin ℝ _ (by simp)⟩ : k))
  have hwA : w ∈ A := (ha _).mpr
    (isAlgebraic_algebraMap (⟨w, IntermediateField.subset_adjoin ℝ _ (by simp)⟩ : k))
  have hLA : L ≤ A := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h1|h1|h1|h1|h1 <;> rw [h1]
    exacts [hIA, hwA, (ha _).mpr hm, (ha _).mpr hx, (ha _).mpr hy]
  have alg : ∀ a ∈ L, IsAlgebraic k a := fun a h => (ha a).mp (hLA h)
  have hiL : I ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hwL : w ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmL : m ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hxL : x ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hyL : y ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hdw : D w ∈ L := by
    rw [h.dw]; exact mul_mem (mul_mem (ofNat_mem _ 2) hwL) hxL
  have hcl := deriv_field hC hiL hwL hdw alg
  exact ⟨L, ⟨{I,w,m,x,y}, by simp, rfl⟩, hiL, hwL, hmL, hxL, hyL,
    f_mem h he hcl hwL hmL hxL hyL, hcl, alg⟩

end
end QS.RankMixed.MixedArc
