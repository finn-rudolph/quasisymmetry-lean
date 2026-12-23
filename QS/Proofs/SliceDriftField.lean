module

public import QS.Proofs.SliceDriftState
public import QS.Proofs.MomentFieldDimension
public import QS.Lib.MomentFieldPlace
public import QS.Lib.MomentFieldAlgebraic
import QS.Lib.MomentFieldCoefficientRational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# State field of a drifting mixed arc

Closure under D follows `MomentFieldPoles` with one extra constant.
For algebraicity, use stability of the relative algebraic closure under d/dw.
The drift shifts the relation between x and y by -w/2, so the energy
equation becomes an inhomogeneous quadratic.
-/

@[expose] public section

namespace QS.SliceDrift

open QS.PeriodicMoment

open QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K] {D : K → K} {I : K}
  {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m h : K}

/-- The state field `L = ℝ(i, w, m, x, y, h)` is closed under `D`: `h'` from `eq4` if `D_* ≠ 0`,
and `h ∈ ℝ(x, y)` if `D_* = 0`. -/
theorem DriftState.deriv_mem_stateField [hK : CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hr : x ^ 2 + y ^ 2 ≠ 0) {f : K}
    (hf : f ∈ IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K)) :
    D f ∈ IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K) := by
  set L := IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K)
  have hD := hC.deriv
  have hwL : w ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmL : m ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hxL : x ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hyL : y ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hhL : h ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hcL : ∀ c : ℝ, algebraMap ℝ K c ∈ L := fun c => IntermediateField.algebraMap_mem L c
  have hDx : D x ∈ L := by
    rw [hs.x_deriv]
    exact sub_mem (mul_mem (sub_mem (mul_mem (ofNat_mem L 2) hyL) hhL) hyL) (mul_mem hwL (hcL _))
  have hDy : D y ∈ L := by
    rw [hs.y_deriv]
    exact mul_mem (sub_mem hhL (mul_mem (ofNat_mem L 2) hyL)) hxL
  have hDh : D h ∈ L := by
    have e4 := hs.eq4
    by_cases hd : dStar (algebraMap ℝ K E) (algebraMap ℝ K lam) x y h = 0
    · -- `h ∈ ℝ(x, y)`
      have hxyL : IntermediateField.adjoin ℝ ({x, y} : Set K) ≤ L :=
        IntermediateField.adjoin.mono ℝ _ _ (by
          intro a ha
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
          tauto)
      have hxA : x ∈ IntermediateField.adjoin ℝ ({x, y} : Set K) :=
        IntermediateField.subset_adjoin ℝ _ (by simp)
      have hyA : y ∈ IntermediateField.adjoin ℝ ({x, y} : Set K) :=
        IntermediateField.subset_adjoin ℝ _ (by simp)
      have he : h = -(algebraMap ℝ K E * y + algebraMap ℝ K lam * (x ^ 2 + y ^ 2) / 2) /
          (x ^ 2 + y ^ 2) := by
        unfold dStar at hd
        rw [eq_div_iff hr]
        linear_combination hd
      rw [he]
      refine hD.deriv_mem_of_adjoin_le hxyL ?_ ?_
      · intro s hs'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
        rcases hs' with rfl | rfl
        · exact hDx
        · exact hDy
      · have hrA := add_mem (pow_mem hxA 2) (pow_mem hyA 2)
        exact div_mem (neg_mem (add_mem (mul_mem (IntermediateField.algebraMap_mem _ E) hyA)
          (div_mem (mul_mem (IntermediateField.algebraMap_mem _ lam) hrA) (ofNat_mem _ 2)))) hrA
    · have he : D h = lForce (algebraMap ℝ K g) (algebraMap ℝ K lam) (algebraMap ℝ K Cc)
          (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
          (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w x y m h /
          dStar (algebraMap ℝ K E) (algebraMap ℝ K lam) x y h := by
        rw [← e4]
        field_simp
      rw [he]
      have hrL := add_mem (pow_mem hxL 2) (pow_mem hyL 2)
      refine div_mem ?_ ?_
      · unfold lForce
        exact sub_mem (add_mem (add_mem (mul_mem (mul_mem hrL hxL) (pow_mem hhL 2))
          (mul_mem (aOne_mem (hcL _) (hcL _) hwL hxL hyL) hhL))
          (aZero_mem (hcL _) (hcL _) (hcL _) hwL hxL hyL))
          (rForce_mem (hcL _) (hcL _) (hcL _) (hcL _) (hcL _) (hcL _) hwL hmL)
      · unfold dStar
        exact add_mem (add_mem (mul_mem hrL hhL) (mul_mem (hcL E) hyL))
          (div_mem (mul_mem (hcL lam) hrL) (ofNat_mem L 2))
  refine hD.deriv_mem_of_adjoin_le le_rfl ?_ hf
  intro s hs'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
  rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hC.deriv_I]
    exact zero_mem L
  · rw [hs.sys.w_deriv]
    exact mul_mem (mul_mem (ofNat_mem L 2) hwL) hxL
  · rw [hs.sys.m_deriv]
    exact add_mem (one_mem L) (mul_mem (mul_mem (ofNat_mem L 2) hyL) (inv_mem hwL))
  · exact hDx
  · exact hDy
  · exact hDh

/-- Algebraic closure contains a root of the inhomogeneous quadratic, including
the linear case. -/
private theorem mem_of_quad [CharZero K] {k : IntermediateField ℝ K} {a b c z : K}
    (ha : a ∈ algebraicClosure k K) (hb : b ∈ algebraicClosure k K)
    (hc : c ∈ algebraicClosure k K) (hne : a = 0 → b ≠ 0)
    (he : a * z ^ 2 - 2 * b * z = c) : z ∈ algebraicClosure k K := by
  by_cases h : a = 0
  · have h2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero (hne h)
    have hz : z = -c / (2 * b) := by
      rw [eq_div_iff h2]
      rw [h] at he
      linear_combination -he
    rw [hz]
    exact div_mem (neg_mem hc) (mul_mem (ofNat_mem _ 2) hb)
  have hs : (1 : K) * (a * z - b) ^ 2 = b ^ 2 + a * c := by linear_combination a * he
  have hm := mem_algebraicClosure_of_sq (one_mem _) (add_mem (pow_mem hb 2) (mul_mem ha hc))
    one_ne_zero hs
  have hz : z = (a * z - b + b) / a := by field_simp; ring
  rw [hz]
  exact div_mem (add_mem hm hb) ha

open Polynomial in
/-- `D` maps the algebraic closure of a `D`-stable intermediate field into itself
(characteristic zero: differentiate the minimal polynomial). -/
private theorem deriv_mem_closure [hK : CharZero K] (hD : IsRealDeriv D)
    {M : IntermediateField ℝ K} (hM : ∀ y ∈ M, D y ∈ M) {x : K}
    (hx : x ∈ algebraicClosure M K) : D x ∈ algebraicClosure M K := by
  set L := algebraicClosure M K
  have hint : IsIntegral M x := mem_algebraicClosure_iff'.mp hx
  have hsep : (minpoly M x).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval M x)
  have e := hD.aeval_eq_sum (minpoly M x) x
  rw [minpoly.aeval, hD.zero] at e
  have hDx : D x = -((minpoly M x).sum (fun n a => D (algebraMap M K a) * x ^ n)) /
      aeval x (derivative (minpoly M x)) := by
    rw [eq_div_iff hne]
    linear_combination -e
  have hML : ∀ y ∈ M, y ∈ L := fun y hy => by
    simpa using IntermediateField.algebraMap_mem L (⟨y, hy⟩ : M)
  have haev : ∀ p : M[X], aeval x p ∈ L := fun p => by
    rw [show x = ((⟨x, hx⟩ : L) : K) from rfl, IntermediateField.aeval_coe]
    exact SetLike.coe_mem _
  rw [hDx]
  refine div_mem (neg_mem ?_) (haev _)
  rw [Polynomial.sum_def]
  refine sum_mem fun n _ => mul_mem (hML _ (hM _ ?_)) (pow_mem hx n)
  simp


/-- For dependent shear and curvature the state is algebraic over ℝ(i,w).
We do not need a formally real coefficient field. -/
theorem DriftState.isAlgebraic_stateField [hK : CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hx : x ≠ 0) (hdep : ¬AlgebraicIndependent ℝ ![m, w])
    {f : K} (hf : f ∈ IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K)) :
    IsAlgebraic (IntermediateField.adjoin ℝ ({I, w} : Set K)) f := by
  set k := IntermediateField.adjoin ℝ ({I, w} : Set K)
  set A' : IntermediateField ℝ K := (algebraicClosure k K).restrictScalars ℝ
  have hA' : ∀ z, z ∈ A' ↔ IsAlgebraic k z := fun z =>
    (IntermediateField.mem_restrictScalars ℝ).trans mem_algebraicClosure_iff
  have hD := hC.deriv
  have hw0 := hs.w_ne
  have h20 : (2 : K) ≠ 0 := by norm_num
  have hw2x : 2 * w * x ≠ 0 := mul_ne_zero (mul_ne_zero h20 hw0) hx
  have hDw : D w ≠ 0 := by
    rw [hs.sys.w_deriv]
    exact hw2x
  have hIk : I ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hwk : w ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hkA : ∀ c ∈ k, c ∈ A' := fun c hc =>
    (hA' c).mpr (isAlgebraic_algebraMap (⟨c, hc⟩ : k))
  -- `w` is transcendental, so `m` is algebraic over `ℝ[w] ⊆ k`
  have hwt : Transcendental ℝ w := fun halg =>
    hDw (hC.deriv_eq_zero_of_isAlgebraic (halg.tower_top _))
  have hle : Algebra.adjoin ℝ ({w} : Set K) ≤ k.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hwk)
  have hmk : IsAlgebraic k m :=
    (isAlgebraic_of_not_algebraicIndependent hwt hdep).tower_top_of_subalgebra_le hle
  have hmA : m ∈ A' := (hA' m).mpr hmk
  -- `D = 2wx·d` on `k`, with `d(k) ⊆ k`
  set d : K → K := fun f => D f * (2 * w * x)⁻¹ with hd_def
  have hd : IsRealDeriv d :=
    ⟨fun a b => by simp only [hd_def, hD.add]; ring, fun a b => by simp only [hd_def, hD.mul]; ring,
      fun c => by simp only [hd_def, hD.const, zero_mul]⟩
  have hdk : ∀ c ∈ k, d c ∈ k := fun c hc => by
    refine hd.deriv_mem_of_adjoin_le le_rfl ?_ hc
    intro s hs'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
    simp only [hd_def]
    rcases hs' with h1 | h1 <;> rw [h1]
    · rw [hC.deriv_I, zero_mul]
      exact zero_mem k
    · rw [hs.sys.w_deriv, mul_inv_cancel₀ hw2x]
      exact one_mem k

  have hda : ∀ z ∈ A', d z ∈ A' := fun _ hz =>
    (IntermediateField.mem_restrictScalars ℝ).mpr
      (deriv_mem_closure hd (M := k) hdk ((IntermediateField.mem_restrictScalars ℝ).mp hz))
  have hwA := hkA _ hwk
  set μ := w ^ 2 * d m with hμ
  have hμA : μ ∈ A' := mul_mem (pow_mem hwA 2) (hda _ hmA)
  have hyμ : y = μ * x - w / 2 := by
    simp only [hμ, hd_def, hs.sys.m_deriv]
    field_simp
    ring
  have hrA : x ^ 2 + y ^ 2 ∈ A' := by
    rw [hs.sys.energy]
    exact sub_mem (A'.algebraMap_mem E) (mul_mem hwA (A'.algebraMap_mem _))
  have hxA : x ∈ A' := by
    have he : (1 + μ ^ 2) * x ^ 2 - 2 * (μ * w / 2) * x = (x ^ 2 + y ^ 2) - (w / 2) ^ 2 := by
      rw [hyμ]
      ring
    have conv : ∀ {z}, z ∈ A' → z ∈ algebraicClosure k K :=
      fun {_} hz => (IntermediateField.mem_restrictScalars ℝ).mp hz
    apply (IntermediateField.mem_restrictScalars ℝ).mpr
    refine mem_of_quad (k := k) (conv (add_mem (one_mem A') (pow_mem hμA 2)))
      (conv (div_mem (mul_mem hμA hwA) (ofNat_mem A' 2)))
      (conv (sub_mem hrA (pow_mem (div_mem hwA (ofNat_mem A' 2)) 2))) ?_ he
    intro h1
    have hμ0 : μ ≠ 0 := by intro h0; rw [h0] at h1; norm_num at h1
    exact div_ne_zero (mul_ne_zero hμ0 hw0) two_ne_zero
  have hyA : y ∈ A' := by
    rw [hyμ]
    exact sub_mem (mul_mem hμA hxA) (div_mem hwA (ofNat_mem A' 2))
  have hhA : h ∈ A' := by
    have eh : h = 2 * y + 2 * w * d y := by
      simp only [hd_def, hs.y_deriv]
      field_simp
      ring
    rw [eh]
    exact add_mem (mul_mem (ofNat_mem A' 2) hyA)
      (mul_mem (mul_mem (ofNat_mem A' 2) hwA) (hda _ hyA))
  have hLA : IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K) ≤ A' :=
    IntermediateField.adjoin_le_iff.mpr (by
      intro s hs'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
      rcases hs' with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1]
      exacts [hkA _ hIk, hkA _ hwk, hmA, hxA, hyA, hhA])
  exact (hA' f).mp (hLA hf)

end QS.SliceDrift
