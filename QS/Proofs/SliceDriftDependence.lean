module

public import QS.Proofs.SliceDriftField
public import QS.Proofs.SliceDriftChart
public import QS.Proofs.MomentFieldDependenceState
import QS.Proofs.SliceDriftDimension
import QS.Lib.MomentFieldValuationBridge
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shear and curvature are dependent

As in `MomentFieldDependenceState`, use the chart contradiction and leading coefficients
unchanged, with `e = (Dζ - 1) / Dr`. The dot derivation still acts coefficientwise at the top
because the new summand `1 / Dr` has positive order.
-/

@[expose] public section

namespace QS.SliceDrift

open QS.PeriodicMoment

open QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

variable {D : K → K} {I : K} {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m h : K}

theorem DriftState.w_eq_r (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    [CharZero K] : w = 4 * (algebraMap ℝ K E - (x ^ 2 + y ^ 2)) := by
  rw [hs.sys.energy]
  simp only [map_inv₀, map_ofNat]
  field_simp
  ring

/-- The state field is algebraic over `ℝ(i, r, m)` when `m` is transcendental over `ℝ(w)`. -/
theorem DriftState.isAlgebraic_over [CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hI : I ^ 2 = -1)
    (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hdim : ¬AlgebraicIndependent ℝ ![w, x + I * y, m])
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ {I, w, x + I * y, m}) h)
    (hwt : Transcendental ℝ w) (hmt : Transcendental (IntermediateField.adjoin ℝ ({w} : Set K)) m)
    {f : K} (hf : f ∈ IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K)) :
    IsAlgebraic (IntermediateField.adjoin ℝ ({I, x ^ 2 + y ^ 2, m} : Set K)) f := by
  set M := IntermediateField.adjoin ℝ ({I, x ^ 2 + y ^ 2, m} : Set K)
  set A' : IntermediateField ℝ K := (algebraicClosure M K).restrictScalars ℝ
  have hA' : ∀ z, z ∈ A' ↔ IsAlgebraic M z := fun z =>
    (IntermediateField.mem_restrictScalars ℝ).trans mem_algebraicClosure_iff
  have hMA : ∀ c ∈ M, c ∈ A' := fun c hc =>
    (hA' c).mpr (isAlgebraic_algebraMap (⟨c, hc⟩ : M))
  have hIM : I ∈ M := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hrM : x ^ 2 + y ^ 2 ∈ M := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmM : m ∈ M := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hwM : w ∈ M := by
    rw [hs.w_eq_r]
    exact mul_mem (ofNat_mem M 4) (sub_mem (IntermediateField.algebraMap_mem M E) hrM)
  -- `p = x + i y` is algebraic over `ℝ(w, m) ≤ M`
  have hp := isAlgebraic_of_not_algebraicIndependent₃ hwt hmt hdim
  have hle : IntermediateField.adjoin ℝ ({w, m} : Set K) ≤ M :=
    IntermediateField.adjoin_le_iff.mpr (by
      intro s hs'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
      rcases hs' with h1 | h1 <;> rw [h1]
      exacts [hwM, hmM])
  have hpA : x + I * y ∈ A' := (hA' _).mpr (hp.tower_top_of_subalgebra_le hle)
  obtain ⟨hxA, hyA⟩ := xy_mem_of (F := A') hI hr (hMA _ hIM) hpA (hMA _ hrM)
  -- `h` is algebraic over `ℝ(i, w, p, m) ≤ A'`, hence over `M`
  have hle2 : IntermediateField.adjoin ℝ ({I, w, x + I * y, m} : Set K) ≤ A' :=
    IntermediateField.adjoin_le_iff.mpr (by
      intro s hs'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
      rcases hs' with h1 | h1 | h1 | h1 <;> rw [h1]
      exacts [hMA _ hIM, hMA _ hwM, hpA, hMA _ hmM])
  have hhA' : IsAlgebraic A' h := halg.tower_top_of_subalgebra_le hle2
  have hhA'' : IsAlgebraic (algebraicClosure M K) h := hhA'
  have hhA : h ∈ A' :=
    (hA' h).mpr (isIntegral_trans (R := M) (A := algebraicClosure M K) h
      hhA''.isIntegral).isAlgebraic
  have hFA : IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K) ≤ A' :=
    IntermediateField.adjoin_le_iff.mpr (by
      intro s hs'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
      rcases hs' with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1]
      exacts [hMA _ hIM, hMA _ hwM, hMA _ hmM, hxA, hyA, hhA])
  exact (hA' f).mp (hFA hf)

/-- An order trivial on `ℝ(w)` is trivial on `ℝ(i, r)`. -/
theorem DriftState.ord_trivial_adjoin_I [CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hI : I ^ 2 = -1)
    {ord : K → ℚ} (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({w} : Set K), c ≠ 0 → ord c = 0) :
    ∀ c ∈ IntermediateField.adjoin ℝ ({I, x ^ 2 + y ^ 2} : Set K), c ≠ 0 → ord c = 0 := by
  set k := IntermediateField.adjoin ℝ ({w} : Set K)
  set A' : IntermediateField ℝ K := (algebraicClosure k K).restrictScalars ℝ
  have hA' : ∀ z, z ∈ A' ↔ IsAlgebraic k z := fun z =>
    (IntermediateField.mem_restrictScalars ℝ).trans mem_algebraicClosure_iff
  have hwk : w ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hrk : x ^ 2 + y ^ 2 ∈ k := by
    rw [hs.sys.energy]
    exact sub_mem (IntermediateField.algebraMap_mem k E)
      (mul_mem hwk (IntermediateField.algebraMap_mem k _))
  have hle : IntermediateField.adjoin ℝ ({I, x ^ 2 + y ^ 2} : Set K) ≤ A' :=
    IntermediateField.adjoin_le_iff.mpr (by
      intro s hs'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
      rcases hs' with h1 | h1 <;> rw [h1]
      · exact (hA' I).mpr ((isAlgebraic_I hI).tower_top k)
      · exact (hA' _).mpr (isAlgebraic_algebraMap (⟨_, hrk⟩ : k)))
  intro c hc hc0
  exact ho.ord_eq_zero_of_isAlgebraic_of_mem hk hc0 ((hA' c).mp (hle hc))

/-- `Y` must have positive degree. If `Y = 2wy` is bounded at the place and `D`
preserves boundedness on the state field (as soon as `D r` and `D m` are bounded), then `eq4`
bounds `R`, whose order is `-n < 0`. -/
theorem DriftState.false_of_bounded_Y [CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hr : x ^ 2 + y ^ 2 ≠ 0) (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0))
    {ord : K → ℚ} (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({w} : Set K), c ≠ 0 → ord c = 0) (hm : ord m = -1)
    (hm0 : m ≠ 0) (hwR : ∀ c : ℝ, w ≠ algebraMap ℝ K c)
    (hDb : ∀ f ∈ IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K),
      OrdGe ord (D (x ^ 2 + y ^ 2)) 0 → OrdGe ord (D m) 0 → OrdGe ord f 0 → OrdGe ord (D f) 0)
    (hY : OrdGe ord (2 * w * y) 0) : False := by
  set k := IntermediateField.adjoin ℝ ({w} : Set K)
  set F := IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K)
  set B := boundedSubring ho
  have hD := hC.deriv
  have hI := hC.I_sq
  have hw0 := hs.w_ne
  have hwk : w ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hck : ∀ c : ℝ, algebraMap ℝ K c ∈ k := fun c => IntermediateField.algebraMap_mem k c
  have hkB : ∀ c ∈ k, c ∈ B := fun c hc => ordGe_of_mem hk hc
  have hrk : x ^ 2 + y ^ 2 ∈ k := by
    rw [hs.sys.energy]
    exact sub_mem (hck E) (mul_mem hwk (hck _))
  have hcB : ∀ c : ℝ, algebraMap ℝ K c ∈ B := fun c => hkB _ (hck c)
  have hwB := hkB _ hwk
  have hrB := hkB _ hrk
  have hro : ord (x ^ 2 + y ^ 2) = 0 := hk _ hrk hr
  have hIF : I ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hwF : w ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hxF : x ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hyF : y ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hhF : h ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hyB : y ∈ B := by
    have e : y = 2 * w * y * (2 * w)⁻¹ := by field_simp
    rw [e]
    exact mul_mem hY (hkB _ (inv_mem (mul_mem (ofNat_mem k 2) hwk)))
  have hxB : x ∈ B := by
    have hx2 : x ^ 2 ∈ B := by
      have e : x ^ 2 = (x ^ 2 + y ^ 2) - y ^ 2 := by ring
      rw [e]
      exact sub_mem hrB (pow_mem hyB 2)
    rcases eq_or_ne x 0 with h0 | h0
    · rw [h0]
      exact zero_mem B
    · rcases (mem_boundedSubring ho).mp hx2 with h2 | h2
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h2) h0
      · refine Or.inr ?_
        rw [ho.pow h0] at h2
        push_cast at h2
        linarith
  have hI0 : I ≠ 0 := fun h0 => by
    rw [h0] at hI
    norm_num at hI
  have hIo : ord I = 0 := by
    have := ho.pow hI0 2
    rw [hI, ho.neg_one] at this
    push_cast at this
    linarith
  have hIB : I ∈ B := OrdGe.of_eq hIo
  have hPP : (x + I * y) * (x - I * y) = x ^ 2 + y ^ 2 := by linear_combination (-y ^ 2) * hI
  have hP0 : x + I * y ≠ 0 := fun h0 => hr (by rw [← hPP, h0, zero_mul])
  have hQ0 : x - I * y ≠ 0 := fun h0 => hr (by rw [← hPP, h0, mul_zero])
  have hPB : x + I * y ∈ B := add_mem hxB (mul_mem hIB hyB)
  have hQB : x - I * y ∈ B := sub_mem hxB (mul_mem hIB hyB)
  have hPo : ord (x + I * y) = 0 := by
    have e := ho.mul _ _ hP0 hQ0
    rw [hPP, hro] at e
    have h1 := ((mem_boundedSubring ho).mp hPB).resolve_left hP0
    have h2 := ((mem_boundedSubring ho).mp hQB).resolve_left hQ0
    linarith
  -- boundedness of `D r`, `D m`
  have hDrB : D (x ^ 2 + y ^ 2) ∈ B := by
    rw [hs.deriv_r]
    exact hkB _ (div_mem (neg_mem (mul_mem hwk hrk)) (ofNat_mem k 2)) |> fun _ => by
      rw [neg_div]
      refine neg_mem ?_
      rw [div_eq_mul_inv]
      exact mul_mem (mul_mem hwB hxB) (hcB 2⁻¹ |> fun h' => by rwa [map_inv₀, map_ofNat] at h')
  have hDmB : D m ∈ B := by
    rw [hs.sys.m_deriv]
    apply add_mem (one_mem B)
    exact mul_mem (mul_mem (hcB 2 |> fun h' => by rwa [map_ofNat] at h') hyB)
      (hkB _ (inv_mem hwk))
  have hPF : x + I * y ∈ F := add_mem hxF (mul_mem hIF hyF)
  have hDPB : D (x + I * y) ∈ B := hDb _ hPF hDrB hDmB hPB
  have hDP : D (x + I * y) = I * (h - 2 * y) * (x + I * y) - w / 4 := by
    rw [hD.add, hD.mul, hs.x_deriv, hs.y_deriv, hC.deriv_I]
    simp only [map_inv₀, map_ofNat]
    linear_combination (2 * y - h) * y * hI
  have hIP : I * (x + I * y) ≠ 0 := mul_ne_zero hI0 hP0
  have hhB : h ∈ B := by
    have e : h = (D (x + I * y) + w / 4) * (I * (x + I * y))⁻¹ + 2 * y := by
      rw [hDP, show I * (h - 2 * y) * (x + I * y) - w / 4 + w / 4 =
        (h - 2 * y) * (I * (x + I * y)) by ring, mul_assoc, mul_inv_cancel₀ hIP, mul_one]
      ring
    have hinv : (I * (x + I * y))⁻¹ ∈ B := OrdGe.of_eq (by
      rw [ho.inv hIP, ho.mul _ _ hI0 hP0, hIo, hPo]
      norm_num)
    rw [e]
    exact add_mem (mul_mem (add_mem hDPB (hkB _ (div_mem hwk (ofNat_mem k 4)))) hinv)
      (mul_mem (ofNat_mem B 2) hyB)
  have hDhB : D h ∈ B := hDb _ hhF hDrB hDmB hhB
  -- `eq4` bounds `R`
  have hcase : algebraMap ℝ K p₃ ≠ 0 ∨ (algebraMap ℝ K p₃ = 0 ∧ algebraMap ℝ K p₂ ≠ 0) ∨
      (algebraMap ℝ K p₃ = 0 ∧ algebraMap ℝ K p₂ = 0 ∧
        3 * algebraMap ℝ K p₁ * w - algebraMap ℝ K α ≠ 0) := by
    by_cases h3 : p₃ = 0
    · by_cases h2 : p₂ = 0
      · have h1 : p₁ ≠ 0 := fun h1 => hp ⟨h1, h2, h3⟩
        refine Or.inr (Or.inr ⟨by rw [h3, map_zero], by rw [h2, map_zero],
          fun h0 => hwR (α / (3 * p₁)) ?_⟩)
        have hc1 : algebraMap ℝ K p₁ ≠ 0 := (map_ne_zero _).mpr h1
        rw [map_div₀, map_mul, map_ofNat]
        field_simp
        linear_combination h0
      · exact Or.inr (Or.inl ⟨by rw [h3, map_zero], (map_ne_zero _).mpr h2⟩)
    · exact Or.inl ((map_ne_zero _).mpr h3)
  obtain ⟨n, hn1, -, hR0, hRo, -, -, -⟩ := forcing_orders_of ho hk hm0 hm hwk hw0
    (hck α) (hck β) (hck p₀) (hck p₁) (hck p₂) (hck p₃) (by norm_num) (by norm_num) hcase
  have hR : rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀)
      (algebraMap ℝ K p₁) (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m =
      (x ^ 2 + y ^ 2) * x * h ^ 2 + aOne (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y * h +
        aZero (algebraMap ℝ K g) (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y -
        dStar (algebraMap ℝ K E) (algebraMap ℝ K lam) x y h * D h := by
    have e := hs.eq4
    simp only [lForce] at e
    linear_combination e
  have h2B : ∀ f ∈ B, f / 2 ∈ B := fun f hf => by
    rw [div_eq_mul_inv]
    exact mul_mem hf (hkB _ (inv_mem (ofNat_mem k 2)))
  have hRB : rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀)
      (algebraMap ℝ K p₁) (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m ∈ B := by
    rw [hR]
    simp only [aOne, aZero, dStar]
    exact sub_mem (add_mem (add_mem (mul_mem (mul_mem hrB hxB) (pow_mem hhB 2))
      (mul_mem (mul_mem hxB (sub_mem (add_mem (mul_mem (hcB _) hrB) (h2B _ (mul_mem hwB hyB)))
        (h2B _ (mul_mem (hcB _) hwB)))) hhB))
      (mul_mem hxB (add_mem (sub_mem (h2B _ (mul_mem (mul_mem (hcB _) hwB) hyB)) (hcB _))
        (mul_mem (mul_mem (hcB _) hwB) hyB))))
      (mul_mem (add_mem (add_mem (mul_mem hrB hhB) (mul_mem (hcB _) hyB))
        (h2B _ (mul_mem (hcB _) hrB))) hDhB)
  rcases (mem_boundedSubring ho).mp hRB with h0 | h0
  · exact hR0 h0
  · rw [hRo] at h0
    linarith

/-- `false_of_subfield` for the mixed-arc state, with `ι = coef₀ J` for a square root `J` of `-1`
fixing the sign `coef_q N = ι coef_q Y`. -/
theorem DriftState.false_of_chart [CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    (hx : x ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0) (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0))
    {ord : K → ℚ} (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({w} : Set K), c ≠ 0 → ord c = 0) (hm : ord m = -1)
    {F : IntermediateField ℝ K} (hDF : ∀ f ∈ F, D f ∈ F) {J : K} (hJF : J ∈ F)
    (hwF : w ∈ F) (hmF : m ∈ F) (hxF : x ∈ F) (hyF : y ∈ F) (hrF : x ^ 2 + y ^ 2 ∈ F)
    (hJ2 : J ^ 2 = -1) (hDJ : D J = 0)
    {κ : Type*} [Field κ] [Algebra ℝ κ] {coef : ℚ → F → κ} {δ : κ → κ}
    (hc : IsSeriesCoef (fun f : F => ord f) coef) (hδ : IsRealDeriv δ)
    (hdot : ∀ f (hf : f ∈ F) q, OrdGe ord f q → OrdGe ord (D f / D (x ^ 2 + y ^ 2)) q ∧
      coef q ⟨D f / D (x ^ 2 + y ^ 2), div_mem (hDF f hf) (hDF _ hrF)⟩ = δ (coef q ⟨f, hf⟩))
    (halg : ∀ q f, IsAlgebraic (IntermediateField.adjoin ℝ
      ({coef 0 ⟨J, hJF⟩, coef 0 ⟨x ^ 2 + y ^ 2, hrF⟩} : Set κ)) (coef q f))
    (hm1 : coef (-1) ⟨m, hmF⟩ = 1)
    (hY0 : 2 * w * y ≠ 0) (hYo : ord (2 * w * y) < 0)
    (hsign : coef (ord (2 * w * y)) ⟨2 * w * x, mul_mem (mul_mem (ofNat_mem F 2) hwF) hxF⟩ =
      coef 0 ⟨J, hJF⟩ *
        coef (ord (2 * w * y)) ⟨2 * w * y, mul_mem (mul_mem (ofNat_mem F 2) hwF) hyF⟩) :
    False := by
  have hD := hs.deriv
  have hw0 := hs.w_ne
  set k := IntermediateField.adjoin ℝ ({w} : Set K)
  have hwk : w ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hrk : x ^ 2 + y ^ 2 ∈ k := by
    rw [hs.sys.energy]
    exact sub_mem (IntermediateField.algebraMap_mem k E)
      (mul_mem hwk (IntermediateField.algebraMap_mem k _))
  have hreal : ∀ c : ℝ, c ≠ 0 → ord (algebraMap ℝ K c) = 0 := fun c hc0 =>
    hk _ (IntermediateField.algebraMap_mem k c) ((map_ne_zero _).mpr hc0)
  have hwo : ord w = 0 := hk w hwk hw0
  have hro : ord (x ^ 2 + y ^ 2) = 0 := hk _ hrk hr
  have hJ0 : J ≠ 0 := fun h0 => by
    rw [h0] at hJ2
    norm_num at hJ2
  have hJo : ord J = 0 := by
    have := ho.pow hJ0 2
    rw [hJ2, ho.neg_one] at this
    push_cast at this
    linarith
  have hreal' : ∀ c : ℝ, c ≠ 0 → (fun f : F => ord f) (algebraMap ℝ F c) = 0 := fun c hc0 => by
    show ord ((algebraMap ℝ F c : F) : K) = 0
    rw [IntermediateField.coe_algebraMap_apply]
    exact hreal c hc0
  have hcw : coef 0 ⟨w, hwF⟩ = 4 * (algebraMap ℝ κ E - coef 0 ⟨x ^ 2 + y ^ 2, hrF⟩) := by
    have e : (⟨w, hwF⟩ : F) = 4 * (algebraMap ℝ F E - ⟨x ^ 2 + y ^ 2, hrF⟩) := by
      apply Subtype.ext
      rw [IntermediateField.coe_mul, coe_ofNat_mem]
      push_cast
      exact hs.w_eq_r
    have h4 : OrdGe (fun f : F => ord f) (4 : F) 0 := by
      have := hreal' 4 (by norm_num)
      rw [map_ofNat] at this
      exact OrdGe.of_eq this
    have hEr : OrdGe (fun f : F => ord f) (algebraMap ℝ F E - ⟨x ^ 2 + y ^ 2, hrF⟩) 0 := by
      refine ordGe_subtype.mpr ?_
      push_cast
      exact ordGe_of_mem hk (sub_mem (IntermediateField.algebraMap_mem k E) hrk)
    rw [e, hc.coef_mul_const h4 hEr, hc.coef_ofNat 4, hc.coef_sub, hc.const]
  obtain ⟨n, a, b, hn, hb, hΦo, hWo, hWc⟩ := W_coef_data (isOrder_subtype ho) hc
    (E := E) (α := α) (β := β) (p₀ := p₀) (p₁ := p₁) (p₂ := p₂) (p₃ := p₃)
    (I := ⟨J, hJF⟩) (w := ⟨w, hwF⟩) (m := ⟨m, hmF⟩) hreal' (ordGe_subtype.mpr (OrdGe.of_eq hJo))
    (fun h0 => hw0 (congrArg Subtype.val h0)) hwo (ordGe_subtype.mpr (OrdGe.of_eq hm)) hm1 hcw hp
  set ΦF := phiForce (algebraMap ℝ F α) (algebraMap ℝ F p₁) (algebraMap ℝ F p₂)
    (algebraMap ℝ F p₃) ⟨w, hwF⟩ ⟨m, hmF⟩ with hΦF
  set WF := chartW (algebraMap ℝ F β) (algebraMap ℝ F p₀) (algebraMap ℝ F α)
    (algebraMap ℝ F p₁) (algebraMap ℝ F p₂) (algebraMap ℝ F p₃) ⟨J, hJF⟩ ⟨w, hwF⟩ ⟨m, hmF⟩
    with hWF
  have hΦK : (ΦF : K) = phiForce (algebraMap ℝ K α) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂)
      (algebraMap ℝ K p₃) w m := by
    rw [hΦF]
    simp only [phiForce]
    push_cast
    rw [coe_ofNat_mem]
  have hWK : (WF : K) = D (fT D E g lam Cc w x y m) + D (fS D E x y) + (m - J * w⁻¹) *
      phiForce (algebraMap ℝ K α) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂)
        (algebraMap ℝ K p₃) w m := by
    rw [hWF, hs.sys.second, sub_add_cancel, ← hΦK]
    simp only [chartW]
    push_cast
    rw [coe_ofNat_mem]
  have hYF : 2 * w * y ∈ F := mul_mem (mul_mem (ofNat_mem F 2) hwF) hyF
  have hNF : 2 * w * x ∈ F := mul_mem (mul_mem (ofNat_mem F 2) hwF) hxF
  have heF : (D (m - J * w⁻¹) - 1) / D (x ^ 2 + y ^ 2) ∈ F :=
    div_mem (sub_mem (hDF _ (sub_mem hmF (mul_mem hJF (inv_mem hwF)))) (one_mem F)) (hDF _ hrF)
  have hDr0 : D (x ^ 2 + y ^ 2) ≠ 0 := by
    rw [hs.deriv_r]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hw0 hx)) two_ne_zero
  refine false_of_subfield ho hc hδ hD hDF (E := E) (K₀ := 16 * g) (σ := -4 * lam - 8 * Cc)
    (μ := -8 * Cc) (a := a) (b := b) (n := n) (I := J) (r := x ^ 2 + y ^ 2) (w := w)
    (Y := 2 * w * y) (N := 2 * w * x) (e := (D (m - J * w⁻¹) - 1) / D (x ^ 2 + y ^ 2))
    (Φ := ΦF) (W := WF) hJF hrF hwF hYF hNF heF ΦF.2 WF.2 hDr0 hdot hreal halg hJ2 hr hro
    hs.w_eq_r hw0 hwo (by ring) ?_ ?_ ?_ hn (ordGe_subtype.mp hΦo) (ordGe_subtype.mp hWo) hWc hb
    hY0 hYo hsign
  · exact hs.chart_e_eq hx hDJ
  · rw [hΦK]
    exact hs.chart_A_eq hx hDJ
  · rw [hWK]
    exact hs.chart_J_eq hx hJ2 hDJ

/-- **Algebraic dependence on the mixed arc.** `DriftState.false_of_place_mw_chart` from the Puiseux
coefficients `exists_puiseux_coef` (with `z = m`): Step 1 (`Y` has a pole),
the dot property `coef_q (D f / D r) = δ (coef_q f)`, the sign of `coef_q N`, then
`false_of_chart`. -/
theorem DriftState.false_of_place_mw_chart [hK : CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hx : x ≠ 0) (_hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (hdim : ¬AlgebraicIndependent ℝ ![w, x + I * y, m])
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ {I, w, x + I * y, m}) h)
    {ord : K → ℚ} (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({w} : Set K), c ≠ 0 → ord c = 0) (hm : ord m = -1) (hm0 : m ≠ 0) :
    False := by
  have hD := hC.deriv
  have hI := hC.I_sq
  have hDI := hC.deriv_I
  have hw0 := hs.w_ne
  have hDr : D (x ^ 2 + y ^ 2) = -(w * x) / 2 := hs.deriv_r
  have hDr0 : D (x ^ 2 + y ^ 2) ≠ 0 := by
    rw [hDr]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hw0 hx)) two_ne_zero
  have hDm := hs.sys.m_deriv
  have hDw0 : D w ≠ 0 := by
    rw [hs.sys.w_deriv]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hw0) hx
  have hwt : Transcendental ℝ w := fun ha =>
    hDw0 (hC.deriv_eq_zero_of_isAlgebraic (ha.tower_top _))
  have hrt : Transcendental ℝ (x ^ 2 + y ^ 2) := fun ha =>
    hDr0 (hC.deriv_eq_zero_of_isAlgebraic (ha.tower_top _))
  have hmt : Transcendental (IntermediateField.adjoin ℝ ({w} : Set K)) m := fun ha => by
    have := ho.ord_eq_zero_of_isAlgebraic_of_mem hk hm0 ha
    rw [hm] at this
    norm_num at this
  have hwR : ∀ c : ℝ, w ≠ algebraMap ℝ K c := fun c hc => hDw0 (by rw [hc]; exact hD.const c)
  set k := IntermediateField.adjoin ℝ ({w} : Set K) with hk_def
  set F := IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K) with hF_def
  have hIF : I ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hwF : w ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmF : m ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hxF : x ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hyF : y ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hrF : x ^ 2 + y ^ 2 ∈ F := add_mem (pow_mem hxF 2) (pow_mem hyF 2)
  have hDF : ∀ f ∈ F, D f ∈ F := fun f hf => hs.deriv_mem_stateField hC hr hf
  obtain ⟨κ, instκ, instAκ, δ, coef, dr, dz, hδ, hc, hz1, -, halgc, hchain, hdr, hdz⟩ :=
    exists_puiseux_coef hI (F := F) ⟨_, Set.toFinite _, rfl⟩ hIF hrF hmF hrt
      (fun f hf => hs.isAlgebraic_over hI hr hdim halg hwt hmt hf) ho
      (hs.ord_trivial_adjoin_I hI ho hk) hm0 hm
  have hδ0 : δ 0 = 0 := hδ.zero
  have hcD : ∀ f : F, D f = D (x ^ 2 + y ^ 2) * (dr f : K) + D m * (dz f : K) :=
    hchain D hD hDI
  have hdrge : ∀ (f : F) (q : ℚ), OrdGe ord (f : K) q → OrdGe ord (dr f : K) q := fun f q hf =>
    ordGe_subtype.mp (ordGe_of_coef_termwise hc hδ0 (fun q' => hdr q' f) (ordGe_subtype.mpr hf))
  -- Step 1: `Y = 2wy` has a pole
  have hDb : ∀ f ∈ F, OrdGe ord (D (x ^ 2 + y ^ 2)) 0 → OrdGe ord (D m) 0 → OrdGe ord f 0 →
      OrdGe ord (D f) 0 := by
    intro f hf h1 h2 h3
    by_cases hf0 : f = 0
    · rw [hf0, hD.zero]
      exact OrdGe.zero 0
    have e : D f = D (x ^ 2 + y ^ 2) * (dr ⟨f, hf⟩ : K) + D m * (dz ⟨f, hf⟩ : K) :=
      hcD ⟨f, hf⟩
    have hz := hdz ⟨f, hf⟩ (fun h0 => hf0 (congrArg Subtype.val h0))
    have hfo : 0 ≤ ord f := h3.resolve_left hf0
    rw [e]
    exact ho.ge_add ((ho.ge_mul h1 (hdrge ⟨f, hf⟩ 0 h3)).mono (by norm_num))
      ((ho.ge_mul h2 (hz.mono (show (0 : ℚ) ≤ ord f + 1 by linarith))).mono (by norm_num))
  have hYu : ¬OrdGe ord (2 * w * y) 0 := fun hY =>
    hs.false_of_bounded_Y hC hr hp ho hk hm hm0 hwR hDb hY
  have hY0 : 2 * w * y ≠ 0 := fun h0 => hYu (Or.inl h0)
  have hYo : ord (2 * w * y) < 0 := by
    by_contra hge
    exact hYu (Or.inr (not_lt.mp hge))
  -- `ord N = ord Y`
  have hwk : w ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hrk : x ^ 2 + y ^ 2 ∈ k := by
    rw [hs.sys.energy]
    exact sub_mem (IntermediateField.algebraMap_mem k E)
      (mul_mem hwk (IntermediateField.algebraMap_mem k _))
  have hwo : ord w = 0 := hk w hwk hw0
  have h4wr : 4 * w ^ 2 * (x ^ 2 + y ^ 2) ∈ k :=
    mul_mem (mul_mem (ofNat_mem k 4) (pow_mem hwk 2)) hrk
  have hN0 : 2 * w * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hw0) hx
  have hNo : ord (2 * w * x) = ord (2 * w * y) := by
    have hex := ho.add_exact (a := -(2 * w * y) ^ 2) (q := 2 * ord (2 * w * y))
      (neg_ne_zero.mpr (pow_ne_zero 2 hY0))
      (by rw [ho.neg (pow_ne_zero 2 hY0), ho.pow hY0]; push_cast; ring)
      (ordGe_of_mem hk h4wr) (by linarith)
    have e : (2 * w * x) ^ 2 = -(2 * w * y) ^ 2 + 4 * w ^ 2 * (x ^ 2 + y ^ 2) := by ring
    have := ho.pow hN0 2
    rw [e, hex.2] at this
    push_cast at this
    linarith
  -- the dot property
  have hm4 : ord (-4 : K) = 0 := by
    have := hk _ (IntermediateField.algebraMap_mem k (-4)) ((map_ne_zero _).mpr (by norm_num))
    rwa [map_neg, map_ofNat] at this
  have hu : OrdGe ord (D m / D (x ^ 2 + y ^ 2)) 0 := by
    have e : D m / D (x ^ 2 + y ^ 2) = -4 * (2 * w * y) / (w ^ 2 * (2 * w * x)) +
        -4 / (2 * w * x) := by
      rw [hDm, hDr]
      field_simp
      ring
    rw [e]
    refine ho.ge_add (OrdGe.of_eq ?_) (Or.inr ?_)
    · rw [ho.div (mul_ne_zero (by norm_num) hY0) (mul_ne_zero (pow_ne_zero 2 hw0) hN0),
        ho.mul _ _ (by norm_num) hY0, ho.mul _ _ (pow_ne_zero 2 hw0) hN0, ho.pow hw0, hwo, hNo, hm4]
      ring
    · rw [ho.div (by norm_num) hN0, hm4, hNo]
      linarith
  have hdot : ∀ f (hf : f ∈ F) q, OrdGe ord f q → OrdGe ord (D f / D (x ^ 2 + y ^ 2)) q ∧
      coef q ⟨D f / D (x ^ 2 + y ^ 2), div_mem (hDF f hf) (hDF _ hrF)⟩ =
        δ (coef q ⟨f, hf⟩) := by
    intro f hf q hfq
    have huF : D m / D (x ^ 2 + y ^ 2) ∈ F := div_mem (hDF m hmF) (hDF _ hrF)
    by_cases hf0 : f = 0
    · subst hf0
      have e0 : (⟨D 0 / D (x ^ 2 + y ^ 2), div_mem (hDF 0 hf) (hDF _ hrF)⟩ : F) = 0 :=
        Subtype.ext (by
          show D 0 / D (x ^ 2 + y ^ 2) = 0
          rw [hD.zero, zero_div])
      have e1 : (⟨0, hf⟩ : F) = 0 := rfl
      refine ⟨by rw [hD.zero, zero_div]; exact OrdGe.zero q, ?_⟩
      rw [e0, e1, hc.coef_zero, hδ0]
    have hz := hdz ⟨f, hf⟩ (fun h0 => hf0 (congrArg Subtype.val h0))
    have hfo : q ≤ ord f := hfq.resolve_left hf0
    have hdzq : OrdGe ord (dz ⟨f, hf⟩ : K) (q + 1) :=
      hz.mono (show q + 1 ≤ ord f + 1 by linarith)
    have e : D f = D (x ^ 2 + y ^ 2) * (dr ⟨f, hf⟩ : K) + D m * (dz ⟨f, hf⟩ : K) :=
      hcD ⟨f, hf⟩
    have e2 : D f / D (x ^ 2 + y ^ 2) =
        (dr ⟨f, hf⟩ : K) + D m / D (x ^ 2 + y ^ 2) * (dz ⟨f, hf⟩ : K) := by
      rw [e, add_div, mul_div_cancel_left₀ _ hDr0, mul_div_right_comm]
    have hsplit : (⟨D f / D (x ^ 2 + y ^ 2), div_mem (hDF f hf) (hDF _ hrF)⟩ : F) =
        dr ⟨f, hf⟩ + ⟨D m / D (x ^ 2 + y ^ 2), huF⟩ * dz ⟨f, hf⟩ := Subtype.ext e2
    have hprod : OrdGe ord (D m / D (x ^ 2 + y ^ 2) * (dz ⟨f, hf⟩ : K)) (q + 1) :=
      (ho.ge_mul hu hdzq).mono (by linarith)
    refine ⟨?_, ?_⟩
    · rw [e2]
      exact ho.ge_add (hdrge _ q hfq) (hprod.mono (by linarith))
    · rw [hsplit, hc.add, hdr, hc.coef_eq_zero_of_ordGe
        (f := ⟨D m / D (x ^ 2 + y ^ 2), huF⟩ * dz ⟨f, hf⟩) (ordGe_subtype.mpr hprod)
        (by linarith : q < q + 1), add_zero]
  -- the sign of `coef_q N`
  have hYF : 2 * w * y ∈ F := mul_mem (mul_mem (ofNat_mem F 2) hwF) hyF
  have hNF : 2 * w * x ∈ F := mul_mem (mul_mem (ofNat_mem F 2) hwF) hxF
  have hI0 : I ≠ 0 := fun h0 => by
    rw [h0] at hI
    norm_num at hI
  have hIo : ord I = 0 := by
    have := ho.pow hI0 2
    rw [hI, ho.neg_one] at this
    push_cast at this
    linarith
  have hIge : OrdGe (fun f : F => ord f) ⟨I, hIF⟩ 0 := ordGe_subtype.mpr (OrdGe.of_eq hIo)
  have hιsq : coef 0 ⟨I, hIF⟩ * coef 0 ⟨I, hIF⟩ = -1 := by
    have e : (⟨I, hIF⟩ : F) * ⟨I, hIF⟩ = -1 := Subtype.ext (by
      rw [IntermediateField.coe_mul, IntermediateField.coe_neg, IntermediateField.coe_one,
        ← sq]
      exact hI)
    have := hc.coef_mul_of hIge hIge (add_zero 0)
    rw [e, hc.coef_neg, hc.coef_one] at this
    exact this.symm
  set q := ord (2 * w * y) with hq
  have hYge : OrdGe (fun f : F => ord f) ⟨2 * w * y, hYF⟩ q := ordGe_subtype.mpr (OrdGe.of_eq rfl)
  have hNge : OrdGe (fun f : F => ord f) ⟨2 * w * x, hNF⟩ q := ordGe_subtype.mpr (OrdGe.of_eq hNo)
  have hsq : coef q ⟨2 * w * x, hNF⟩ * coef q ⟨2 * w * x, hNF⟩ +
      coef q ⟨2 * w * y, hYF⟩ * coef q ⟨2 * w * y, hYF⟩ = 0 := by
    have hRF : 4 * w ^ 2 * (x ^ 2 + y ^ 2) ∈ F :=
      mul_mem (mul_mem (ofNat_mem F 4) (pow_mem hwF 2)) hrF
    have e : (⟨2 * w * x, hNF⟩ : F) * ⟨2 * w * x, hNF⟩ + ⟨2 * w * y, hYF⟩ * ⟨2 * w * y, hYF⟩ =
        ⟨4 * w ^ 2 * (x ^ 2 + y ^ 2), hRF⟩ := Subtype.ext (by
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_mul]
      show (2 * w * x) * (2 * w * x) + (2 * w * y) * (2 * w * y) = 4 * w ^ 2 * (x ^ 2 + y ^ 2)
      ring)
    have h1 := hc.coef_mul_of hNge hNge rfl
    have h2 := hc.coef_mul_of hYge hYge rfl
    have h3 : coef (q + q) ⟨4 * w ^ 2 * (x ^ 2 + y ^ 2), hRF⟩ = 0 :=
      hc.coef_eq_zero_of_ordGe (ordGe_subtype.mpr (ordGe_of_mem hk h4wr)) (by linarith)
    have := hc.add (q + q) (⟨2 * w * x, hNF⟩ * ⟨2 * w * x, hNF⟩)
      (⟨2 * w * y, hYF⟩ * ⟨2 * w * y, hYF⟩)
    rw [e, h3, h1, h2] at this
    exact this.symm
  have hfac : (coef q ⟨2 * w * x, hNF⟩ - coef 0 ⟨I, hIF⟩ * coef q ⟨2 * w * y, hYF⟩) *
      (coef q ⟨2 * w * x, hNF⟩ + coef 0 ⟨I, hIF⟩ * coef q ⟨2 * w * y, hYF⟩) = 0 := by
    linear_combination hsq - coef q ⟨2 * w * y, hYF⟩ * coef q ⟨2 * w * y, hYF⟩ * hιsq
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact hs.false_of_chart hx hr hp ho hk hm hDF hIF hwF hmF hxF hyF hrF hI hDI hc hδ hdot
      halgc hz1 hY0 hYo (sub_eq_zero.mp h1)
  · have hJF : -I ∈ F := neg_mem hIF
    have hcJ : coef 0 ⟨-I, hJF⟩ = -coef 0 ⟨I, hIF⟩ := by
      have e : (⟨-I, hJF⟩ : F) = -⟨I, hIF⟩ := rfl
      rw [e, hc.coef_neg]
    have hle : IntermediateField.adjoin ℝ
        ({coef 0 ⟨I, hIF⟩, coef 0 ⟨x ^ 2 + y ^ 2, hrF⟩} : Set κ) ≤
        IntermediateField.adjoin ℝ ({coef 0 ⟨-I, hJF⟩, coef 0 ⟨x ^ 2 + y ^ 2, hrF⟩} : Set κ) :=
      IntermediateField.adjoin_le_iff.mpr (by
        intro s hs'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
        rcases hs' with h2 | h2 <;> rw [h2]
        · have : coef 0 ⟨I, hIF⟩ = -coef 0 ⟨-I, hJF⟩ := by rw [hcJ, neg_neg]
          rw [this]
          exact neg_mem (IntermediateField.subset_adjoin ℝ _ (by simp))
        · exact IntermediateField.subset_adjoin ℝ _ (by simp))
    refine hs.false_of_chart hx hr hp ho hk hm hDF hJF hwF hmF hxF hyF hrF
      (by rw [neg_sq]; exact hI) (by rw [hD.neg, hDI, neg_zero]) hc hδ hdot
      (fun q f => (halgc q f).tower_top_of_subalgebra_le hle) hz1 hY0 hYo ?_
    rw [hcJ]
    linear_combination h1

/-- `m` and `w` are algebraically dependent over `ℝ`: otherwise `m` is transcendental over `ℝ(w)`,
has a pole at a place trivial on `ℝ(w)` (`exists_order_pole`), and `false_of_place_mw_chart`
applies. -/
theorem DriftState.not_algebraicIndependent_mw [hK : CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0))
    (hdim : ¬AlgebraicIndependent ℝ ![w, x + I * y, m])
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ {I, w, x + I * y, m}) h) :
    ¬AlgebraicIndependent ℝ ![m, w] := by
  intro hind
  have h1 := hind.transcendental_adjoin (s := ({1} : Set (Fin 2))) (i := 0) (by simp)
  rw [Set.image_singleton] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  obtain ⟨ord, ho, hk, hm⟩ :=
    exists_order_pole (IntermediateField.transcendental_adjoin_iff.mpr h1)
  exact hs.false_of_place_mw_chart hC hx hy hr hp hdim halg ho hk hm (by simpa using hind.ne_zero 0)

end QS.SliceDrift
