module

public import QS.Proofs.MomentFieldDimension
public import QS.Proofs.MomentFieldHigherPole
public import QS.Lib.MomentFieldPlace
public import QS.Lib.MomentFieldAlgebraic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# The scalar moment has no pole

`IsMixedArcState.dS_eq_zero_of_dependent`: if `m` and `w` are algebraically dependent, the first
moment is constant, `D S = 0`. It is proved from

* `IsMixedArcState.ordGe_S_of_dependent`: `S` has no pole for any order of `K` trivial on
  `ℝ(i)`, from the field `L = ℝ(i, w, m, x, y, h)` (closed under `D`,
  `IsMixedArcState.deriv_mem_stateField`; algebraic over `ℝ(i, w)`,
  `IsMixedArcState.isAlgebraic_stateField`), the lemma `exists_power_rule`, and the cases of
  `MomentFieldPoleCases` and `MomentFieldHigherPole`;
* `IsComplexConstants.deriv_eq_zero_of_ordGe` (`MomentFieldPlace`): absence of poles implies
  constancy, from the lemma `exists_order_pole`.
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K] {D : K → K} {I : K}
  {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m h : K}

/-- The state field `L = ℝ(i, w, m, x, y, h)` is closed under `D`: `h'` from `eq4` if `D_* ≠ 0`,
and `h ∈ ℝ(x, y)` if `D_* = 0`. -/
theorem IsMixedArcState.deriv_mem_stateField [hK : CharZero K]
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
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
    exact mul_mem (mul_mem (ofNat_mem L 2) hyL) (inv_mem hwL)
  · exact hDx
  · exact hDy
  · exact hDh

open Polynomial in
/-- If `m, w` are algebraically dependent, the state field `ℝ(i, w, m, x, y, h)` is algebraic over
`ℝ(i, w)`. `w` is transcendental (`w' = 2wx ≠ 0`, `deriv_eq_zero_of_isAlgebraic`), so `m` is
algebraic over `ℝ(w)`; differentiating its minimal polynomial (`D = 2wx·d` on `ℝ(i, w)` with
`d(ℝ(i, w)) ⊆ ℝ(i, w)`, separability) gives `y = μ x` with `μ ∈ ℝ(i, w, m)`; then
`x²(1 + μ²) = r ≠ 0` makes `x` algebraic, and `h (x + μ y) = μ' x - μ w/4 + 2y(x + μ y)` from
`y' = (h - 2y)x`, `x' = (2y - h)y - w/4`. -/
theorem IsMixedArcState.isAlgebraic_stateField [hK : CharZero K]
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hx : x ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0) (hdep : ¬AlgebraicIndependent ℝ ![m, w])
    {f : K} (hf : f ∈ IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K)) :
    IsAlgebraic (IntermediateField.adjoin ℝ ({I, w} : Set K)) f := by
  set k := IntermediateField.adjoin ℝ ({I, w} : Set K)
  set A' : IntermediateField ℝ K := (algebraicClosure k K).restrictScalars ℝ
  have hA' : ∀ z, z ∈ A' ↔ IsAlgebraic k z := fun z =>
    (IntermediateField.mem_restrictScalars ℝ).trans mem_algebraicClosure_iff
  have hD := hC.deriv
  have hw0 := hs.w_ne
  have h20 : (2 : K) ≠ 0 := by norm_num
  have hν : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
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
  -- implicit differentiation of the minimal polynomial of `m`: `y = μ x`, `μ ∈ ℝ(i, w, m)`
  set F := IntermediateField.adjoin ℝ ({I, w, m} : Set K)
  have hkF : ∀ c ∈ k, c ∈ F := fun c hc => IntermediateField.adjoin.mono ℝ _ _ (by
    intro s hs'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs' ⊢
    tauto) hc
  have hmF : m ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have haevF : ∀ p : k[X], aeval m p ∈ F := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | monomial n c =>
      rw [aeval_monomial, IntermediateField.algebraMap_apply]
      exact mul_mem (hkF _ c.2) (pow_mem hmF n)
  have hsep : (minpoly k m).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hmk.isIntegral)
  have hq' : aeval m (derivative (minpoly k m)) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval k m)
  have e := hD.aeval_eq (minpoly k m) m
  rw [minpoly.aeval, hD.zero] at e
  set N := (minpoly k m).sum (fun n c => d (c : K) * m ^ n) with hN
  have hcancel : ∀ a b : K, 2 * w * x * (a * (2 * w * x)⁻¹ * b) = a * b := fun a b => by
    rw [show 2 * w * x * (a * (2 * w * x)⁻¹ * b) = a * b * (2 * w * x * (2 * w * x)⁻¹) by ring,
      mul_inv_cancel₀ hw2x, mul_one]
  have hsum : (minpoly k m).sum (fun n c => D (c : K) * m ^ n) = 2 * w * x * N := by
    rw [hN, Polynomial.sum, Polynomial.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hd_def]
    rw [hcancel]
  have hNF : N ∈ F := by
    rw [hN, Polynomial.sum]
    exact sum_mem fun n _ => mul_mem (hkF _ (hdk _ ((minpoly k m).coeff n).2)) (pow_mem hmF n)
  set μ := -(w ^ 2 * N) / aeval m (derivative (minpoly k m)) with hμ
  have hμF : μ ∈ F := div_mem (neg_mem (mul_mem (pow_mem (hkF _ hwk) 2) hNF)) (haevF _)
  have hyμ : y = μ * x := by
    rw [hsum, hs.sys.m_deriv] at e
    rw [hμ, div_mul_eq_mul_div, eq_div_iff hq']
    linear_combination (-w / 2) * e + (-(aeval m (derivative (minpoly k m))) * y) * hν
  have hxr : (1 + μ ^ 2) * x ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hyμ]
    ring
  have h1μ : 1 + μ ^ 2 ≠ 0 := fun h0 => hr (by rw [← hxr, h0, zero_mul])
  -- `x, y` are algebraic
  have hFA : ∀ z ∈ F, z ∈ A' := fun z hz => by
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hz
    intro s hs'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
    rcases hs' with h1 | h1 | h1 <;> rw [h1]
    exacts [hkA _ hIk, hkA _ hwk, hmA]
  have hμA := hFA _ hμF
  have hrA : x ^ 2 + y ^ 2 ∈ A' := by
    rw [hs.sys.energy]
    exact sub_mem (A'.algebraMap_mem E) (mul_mem (hkA _ hwk) (A'.algebraMap_mem _))
  have hxA : x ∈ A' := by
    have h1 : 1 + μ ^ 2 ∈ A' := add_mem (one_mem _) (pow_mem hμA 2)
    exact (IntermediateField.mem_restrictScalars ℝ).mpr (mem_algebraicClosure_of_sq
      ((IntermediateField.mem_restrictScalars ℝ).mp h1)
      ((IntermediateField.mem_restrictScalars ℝ).mp hrA) h1μ hxr)
  have hyA : y ∈ A' := by
    rw [hyμ]
    exact mul_mem hμA hxA
  -- `h` from `y' = (h - 2y)x`, `x' = (2y - h)y - w/4`, `y = μ x`
  set M := IntermediateField.adjoin ℝ ({I, w, m, x, y} : Set K)
  have hFM : F ≤ M := IntermediateField.adjoin.mono ℝ _ _ (by
    intro s hs'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs' ⊢
    tauto)
  have hMA : M ≤ A' := IntermediateField.adjoin_le_iff.mpr (by
    intro s hs'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
    rcases hs' with h1 | h1 | h1 | h1 | h1 <;> rw [h1]
    exacts [hkA _ hIk, hkA _ hwk, hmA, hxA, hyA])
  have hwM : w ∈ M := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hxM : x ∈ M := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hyM : y ∈ M := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hDμ : D μ ∈ M := by
    refine hD.deriv_mem_of_adjoin_le hFM ?_ hμF
    intro s hs'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
    rcases hs' with h1 | h1 | h1 <;> rw [h1]
    · rw [hC.deriv_I]
      exact zero_mem M
    · rw [hs.sys.w_deriv]
      exact mul_mem (mul_mem (ofNat_mem M 2) hwM) hxM
    · rw [hs.sys.m_deriv]
      exact mul_mem (mul_mem (ofNat_mem M 2) hyM) (inv_mem hwM)
  have e3 : D y = D μ * x + μ * D x := by
    rw [hyμ, hD.mul]
  have hhμ : h * (x + μ * y) =
      D μ * x - μ * (w * algebraMap ℝ K 4⁻¹) + 2 * y * (x + μ * y) := by
    linear_combination (-1 : K) * hs.y_deriv + μ * hs.x_deriv + e3
  have hx1 : x + μ * y ≠ 0 := by
    intro h0
    have e4 : x * (1 + μ ^ 2) = x + μ * y := by
      rw [hyμ]
      ring
    rw [h0] at e4
    exact h1μ ((mul_eq_zero.mp e4).resolve_left hx)
  have hhA : h ∈ A' := by
    have e5 : h = (D μ * x - μ * (w * algebraMap ℝ K 4⁻¹) + 2 * y * (x + μ * y)) /
        (x + μ * y) := by
      rw [eq_div_iff hx1]
      exact hhμ
    rw [e5]
    exact div_mem (add_mem (sub_mem (mul_mem (hMA hDμ) hxA)
      (mul_mem hμA (mul_mem (hkA _ hwk) (A'.algebraMap_mem _))))
      (mul_mem (mul_mem (ofNat_mem _ 2) hyA) (add_mem hxA (mul_mem hμA hyA))))
      (add_mem hxA (mul_mem hμA hyA))
  have hLA : IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K) ≤ A' :=
    IntermediateField.adjoin_le_iff.mpr (by
      intro s hs'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
      rcases hs' with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1]
      exacts [hkA _ hIk, hkA _ hwk, hmA, hxA, hyA, hhA])
  exact (hA' f).mp (hLA hf)

/-- If `m, w` are algebraically dependent, `S` has no pole for any order of `K` trivial on `ℝ(i)`.
An order trivial on `L = ℝ(i, w, m, x, y, h)` gives `ord S = 0`; otherwise `L` is a function
field of one variable over `ℂ` (`isAlgebraic_stateField`) closed under `D`
(`deriv_mem_stateField`), the power rule holds (`exists_power_rule`), and
`ordGe_S_of_powerRule` applies. -/
theorem IsMixedArcState.ordGe_S_of_dependent [hK : CharZero K]
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hE : 0 < E) (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (hdep : ¬AlgebraicIndependent ℝ ![m, w])
    {ord : K → ℚ} (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0) :
    OrdGe ord (fS D E x y) 0 := by
  set L := IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K)
  have hIL : I ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hwL : w ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmL : m ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hxL : x ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hyL : y ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hcl : ∀ f ∈ L, D f ∈ L := fun f hf => hs.deriv_mem_stateField hC hr hf
  have hSL : fS D E x y ∈ L := by
    unfold fS
    exact add_mem (sub_mem (mul_mem hxL (hcl _ hyL)) (mul_mem hyL (hcl _ hxL)))
      (mul_mem (add_mem (L.algebraMap_mem E) (add_mem (pow_mem hxL 2) (pow_mem hyL 2))) hyL)
  by_cases hnt : ∃ f ∈ L, f ≠ 0 ∧ ord f ≠ 0
  · have hDw : D w ≠ 0 := by
      rw [hs.sys.w_deriv]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hs.w_ne) hx
    obtain ⟨u, θ, σ, hpr⟩ := exists_power_rule hC.deriv hC.I_sq hC.deriv_I hIL
      ⟨_, Set.toFinite _, rfl⟩ hcl hwL hDw
      (fun f hf => hs.isAlgebraic_stateField hC hx hr hdep hf) ho hk hnt
    exact hs.ordGe_S_of_powerRule hC hE hx hy hr hp
      ⟨ho, hk, hpr, hwL, hxL, hyL, hmL, hIL, IntermediateField.subset_adjoin ℝ _ (by simp)⟩
  · by_cases hS0 : fS D E x y = 0
    · exact Or.inl hS0
    · have h0 : ord (fS D E x y) = 0 := by
        by_contra h'
        exact hnt ⟨_, hSL, hS0, h'⟩
      exact Or.inr h0.ge

/-- Algebraic dependence of `m, w` makes the first moment constant: `S` has no poles
(`ordGe_S_of_dependent`), hence is constant (`deriv_eq_zero_of_ordGe`). -/
theorem IsMixedArcState.dS_eq_zero_of_dependent [hK : CharZero K]
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hE : 0 < E) (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (hdep : ¬AlgebraicIndependent ℝ ![m, w]) :
    D (fS D E x y) = 0 :=
  hC.deriv_eq_zero_of_ordGe fun _ ho hk => hs.ordGe_S_of_dependent hC hE hx hy hr hp hdep ho hk

end QS.PeriodicMoment
