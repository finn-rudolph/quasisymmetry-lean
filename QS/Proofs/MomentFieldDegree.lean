module

public import QS.Proofs.MomentFieldDimension
public import QS.Lib.MomentFieldPuiseux
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import QS.Proofs.MomentFieldValuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `w`, `p = x + iy` and `m` are algebraically dependent

`IsMixedArcState.not_algebraicIndependent_wpm`, from the Newton–Puiseux lemma
`QS.MomentField.exists_puiseux_order` (place at `m = ∞`, `s = w`, `t = p`, `z = m`) and the order
argument of `MomentFieldValuation`. Here:

* `forcing_orders`: `ord R = -n` with `n = deg P ∈ {1, 2, 3}` (for `n = 1` this uses `w ∉ ℝ`),
  `R_w ≥ -n`, `R_m ≥ 1 - n`, `Φ ≥ 1 - n`;
* `x, y ∈ ℝ(i, w, p)` (`xy_mem_of`), so all coefficients of `eq4` and `eqStar` have order `≥ 0`;
* `∂_t r = ∂_t R = 0` (`r, R ∈ ℝ(w, m)`), `∂_t y · (i p) = x`, and the chain rule
  `h' = 2wx ∂_s h + (i p h + c₀) ∂_t h + (2y/w) ∂_z h`.
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

section Poly

variable {K : Type*} [Field K] [Algebra ℝ K] {ord : K → ℚ} {k : IntermediateField ℝ K} {m : K}

theorem ordGe_of_mem (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) {c : K} (hc : c ∈ k) :
    OrdGe ord c 0 := by
  by_cases h0 : c = 0
  · exact Or.inl h0
  · exact Or.inr (hk c hc h0).ge

theorem ordGe_term (ho : IsOrder ord) (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) (hmo : ord m = -1)
    {a : K} (ha : a ∈ k) (j : ℕ) {n : ℚ} (hj : a = 0 ∨ (j : ℚ) ≤ n) :
    OrdGe ord (a * m ^ j) (-n) := by
  rcases hj with h0 | hj
  · rw [h0, zero_mul]
    exact OrdGe.zero _
  · exact (ho.ge_mul (ordGe_of_mem hk ha) (ho.ge_pow (OrdGe.of_eq hmo) j)).mono (by linarith)

/-- A polynomial of degree `≤ n` in `m` over `k` has order `≥ -n`. -/
theorem ordGe_cubic (ho : IsOrder ord) (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) (hmo : ord m = -1)
    {a3 a2 a1 a0 : K} {n : ℚ} (h3 : a3 ∈ k) (h2 : a2 ∈ k) (h1 : a1 ∈ k) (h0 : a0 ∈ k)
    (c3 : a3 = 0 ∨ 3 ≤ n) (c2 : a2 = 0 ∨ 2 ≤ n) (c1 : a1 = 0 ∨ 1 ≤ n) (c0 : 0 ≤ n) :
    OrdGe ord (a3 * m ^ 3 + a2 * m ^ 2 + a1 * m + a0) (-n) := by
  have t3 := ordGe_term ho hk hmo h3 3 (n := n) (c3.imp id fun h => by push_cast; linarith)
  have t2 := ordGe_term ho hk hmo h2 2 (n := n) (c2.imp id fun h => by push_cast; linarith)
  have t1 := ordGe_term ho hk hmo h1 1 (n := n) (c1.imp id fun h => by push_cast; linarith)
  rw [pow_one] at t1
  exact ho.ge_add (ho.ge_add (ho.ge_add t3 t2) t1) ((ordGe_of_mem hk h0).mono (by linarith))

/-- A polynomial in `m` over `k` with a single term of lowest order has that order. -/
theorem ord_lead (ho : IsOrder ord) (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) (hm : m ≠ 0)
    (hmo : ord m = -1) {a rest : K} (ha : a ∈ k) (ha0 : a ≠ 0) (j : ℕ) {q : ℚ}
    (hrest : OrdGe ord rest q) (hq : -(j : ℚ) < q) :
    a * m ^ j + rest ≠ 0 ∧ ord (a * m ^ j + rest) = -j :=
  ho.add_exact (mul_ne_zero ha0 (pow_ne_zero j hm))
    (by rw [ho.mul _ _ ha0 (pow_ne_zero j hm), hk a ha ha0, ho.pow hm, hmo]; ring) hrest hq

/-- The orders of the forcing terms, for constants in `k`. -/
theorem forcing_orders_of (ho : IsOrder ord) (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) (hm : m ≠ 0)
    (hmo : ord m = -1) {w ca cb c0 c1 c2 c3 : K} (hw : w ∈ k) (hw0 : w ≠ 0) (hca : ca ∈ k)
    (hcb : cb ∈ k) (hc0 : c0 ∈ k) (hc1 : c1 ∈ k) (hc2 : c2 ∈ k) (hc3 : c3 ∈ k)
    (h2K : (2 : K) ≠ 0) (h3K : (3 : K) ≠ 0)
    (hcase : c3 ≠ 0 ∨ (c3 = 0 ∧ c2 ≠ 0) ∨ (c3 = 0 ∧ c2 = 0 ∧ 3 * c1 * w - ca ≠ 0)) :
    ∃ n : ℚ, 1 ≤ n ∧ n ≤ 3 ∧ rForce ca cb c0 c1 c2 c3 w m ≠ 0 ∧
      ord (rForce ca cb c0 c1 c2 c3 w m) = -n ∧
      OrdGe ord (rForceW ca cb c0 c1 c2 c3 w m) (-n) ∧
      OrdGe ord (rForceM ca c1 c2 c3 w m) (1 - n) ∧
      OrdGe ord (phiForce ca c1 c2 c3 w m) (1 - n) := by
  have hwi : w⁻¹ ∈ k := inv_mem hw
  have eW : rForceW ca cb c0 c1 c2 c3 w m =
      c3 * w * m ^ 3 + 3 * c2 * w * m ^ 2 + (3 * c1 * w - ca / 2) * m + (c0 * w - cb / 2) := by
    unfold rForceW
    ring
  have eM : rForceM ca c1 c2 c3 w m = 0 * m ^ 3 + 3 * c3 * w ^ 2 / 2 * m ^ 2 +
      3 * c2 * w ^ 2 * m + (3 * c1 * w ^ 2 / 2 + c3 / 2 - ca * w / 2) := by
    unfold rForceM
    ring
  have eP : phiForce ca c1 c2 c3 w m = 0 * m ^ 3 + c3 * w * m ^ 2 + 2 * c2 * w * m +
      (c1 * w + c3 * w * w⁻¹ ^ 2 - ca) := by
    unfold phiForce
    ring
  have m3 : c3 * w ∈ k := mul_mem hc3 hw
  have m2 : 3 * c2 * w ∈ k := mul_mem (mul_mem (ofNat_mem k 3) hc2) hw
  have m1 : 3 * c1 * w - ca / 2 ∈ k :=
    sub_mem (mul_mem (mul_mem (ofNat_mem k 3) hc1) hw) (div_mem hca (ofNat_mem k 2))
  have m0 : c0 * w - cb / 2 ∈ k := sub_mem (mul_mem hc0 hw) (div_mem hcb (ofNat_mem k 2))
  have n2 : 3 * c3 * w ^ 2 / 2 ∈ k :=
    div_mem (mul_mem (mul_mem (ofNat_mem k 3) hc3) (pow_mem hw 2)) (ofNat_mem k 2)
  have n1 : 3 * c2 * w ^ 2 ∈ k := mul_mem (mul_mem (ofNat_mem k 3) hc2) (pow_mem hw 2)
  have n0 : 3 * c1 * w ^ 2 / 2 + c3 / 2 - ca * w / 2 ∈ k :=
    sub_mem (add_mem (div_mem (mul_mem (mul_mem (ofNat_mem k 3) hc1) (pow_mem hw 2))
      (ofNat_mem k 2)) (div_mem hc3 (ofNat_mem k 2))) (div_mem (mul_mem hca hw) (ofNat_mem k 2))
  have f1 : 2 * c2 * w ∈ k := mul_mem (mul_mem (ofNat_mem k 2) hc2) hw
  have f0 : c1 * w + c3 * w * w⁻¹ ^ 2 - ca ∈ k :=
    sub_mem (add_mem (mul_mem hc1 hw) (mul_mem (mul_mem hc3 hw) (pow_mem hwi 2))) hca
  have r3 : c3 * w ^ 2 / 2 ∈ k := div_mem (mul_mem hc3 (pow_mem hw 2)) (ofNat_mem k 2)
  have r2 : 3 * c2 * w ^ 2 / 2 ∈ k :=
    div_mem (mul_mem (mul_mem (ofNat_mem k 3) hc2) (pow_mem hw 2)) (ofNat_mem k 2)
  have r1 : (3 * c1 * w ^ 2 + c3 - ca * w) / 2 ∈ k :=
    div_mem (sub_mem (add_mem (mul_mem (mul_mem (ofNat_mem k 3) hc1) (pow_mem hw 2)) hc3)
      (mul_mem hca hw)) (ofNat_mem k 2)
  have r0 : (c0 * w ^ 2 + c2 - cb * w) / 2 ∈ k :=
    div_mem (sub_mem (add_mem (mul_mem hc0 (pow_mem hw 2)) hc2) (mul_mem hcb hw)) (ofNat_mem k 2)
  have z0 : (0 : K) ∈ k := zero_mem k
  rcases hcase with h3 | ⟨h3, h2⟩ | ⟨h3, h2, h1⟩
  · have e : rForce ca cb c0 c1 c2 c3 w m = c3 * w ^ 2 / 2 * m ^ 3 +
        (0 * m ^ 3 + 3 * c2 * w ^ 2 / 2 * m ^ 2 + (3 * c1 * w ^ 2 + c3 - ca * w) / 2 * m +
          (c0 * w ^ 2 + c2 - cb * w) / 2) := by
      unfold rForce
      ring
    have hl := ord_lead ho hk hm hmo r3 (div_ne_zero (mul_ne_zero h3 (pow_ne_zero 2 hw0)) h2K) 3
      (ordGe_cubic ho hk hmo (n := 2) z0 r2 r1 r0 (Or.inl rfl) (Or.inr (by norm_num))
        (Or.inr (by norm_num)) (by norm_num)) (by norm_num)
    refine ⟨3, by norm_num, le_rfl, by rw [e]; exact hl.1, by rw [e, hl.2]; norm_num, ?_, ?_, ?_⟩
    · rw [eW]
      exact ordGe_cubic ho hk hmo m3 m2 m1 m0 (Or.inr le_rfl) (Or.inr (by norm_num))
        (Or.inr (by norm_num)) (by norm_num)
    · rw [eM]
      exact (ordGe_cubic ho hk hmo (n := 2) z0 n2 n1 n0 (Or.inl rfl) (Or.inr le_rfl)
        (Or.inr (by norm_num)) (by norm_num)).mono (by norm_num)
    · rw [eP]
      exact (ordGe_cubic ho hk hmo (n := 2) z0 m3 f1 f0 (Or.inl rfl) (Or.inr le_rfl)
        (Or.inr (by norm_num)) (by norm_num)).mono (by norm_num)
  · subst h3
    have e : rForce ca cb c0 c1 c2 0 w m = 3 * c2 * w ^ 2 / 2 * m ^ 2 +
        (0 * m ^ 3 + 0 * m ^ 2 + (3 * c1 * w ^ 2 + 0 - ca * w) / 2 * m +
          (c0 * w ^ 2 + c2 - cb * w) / 2) := by
      unfold rForce
      ring
    have hl := ord_lead ho hk hm hmo r2
      (div_ne_zero (mul_ne_zero (mul_ne_zero h3K h2) (pow_ne_zero 2 hw0)) h2K) 2
      (ordGe_cubic ho hk hmo (n := 1) z0 z0 r1 r0 (Or.inl rfl) (Or.inl rfl)
        (Or.inr le_rfl) (by norm_num)) (by norm_num)
    refine ⟨2, by norm_num, by norm_num, by rw [e]; exact hl.1, by rw [e, hl.2]; norm_num, ?_, ?_,
      ?_⟩
    · rw [eW]
      exact ordGe_cubic ho hk hmo m3 m2 m1 m0 (Or.inl (zero_mul _)) (Or.inr le_rfl)
        (Or.inr (by norm_num)) (by norm_num)
    · rw [eM]
      exact (ordGe_cubic ho hk hmo (n := 1) z0 n2 n1 n0 (Or.inl rfl) (Or.inl (by ring))
        (Or.inr le_rfl) (by norm_num)).mono (by norm_num)
    · rw [eP]
      exact (ordGe_cubic ho hk hmo (n := 1) z0 m3 f1 f0 (Or.inl rfl) (Or.inl (zero_mul _))
        (Or.inr le_rfl) (by norm_num)).mono (by norm_num)
  · subst h3 h2
    have e : rForce ca cb c0 c1 0 0 w m = w * (3 * c1 * w - ca) / 2 * m ^ 1 +
        (0 * m ^ 3 + 0 * m ^ 2 + 0 * m + (c0 * w ^ 2 + 0 - cb * w) / 2) := by
      unfold rForce
      ring
    have hl := ord_lead ho hk hm hmo (a := w * (3 * c1 * w - ca) / 2)
      (div_mem (mul_mem hw (sub_mem (mul_mem (mul_mem (ofNat_mem k 3) hc1) hw) hca))
        (ofNat_mem k 2)) (div_ne_zero (mul_ne_zero hw0 h1) h2K) 1
      (ordGe_cubic ho hk hmo (n := 0) z0 z0 z0 r0 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) le_rfl)
      (by norm_num)
    refine ⟨1, le_rfl, by norm_num, by rw [e]; exact hl.1, by rw [e, hl.2]; norm_num, ?_, ?_, ?_⟩
    · rw [eW]
      exact ordGe_cubic ho hk hmo m3 m2 m1 m0 (Or.inl (zero_mul _)) (Or.inl (by ring))
        (Or.inr le_rfl) (by norm_num)
    · rw [eM]
      exact (ordGe_cubic ho hk hmo (n := 0) z0 n2 n1 n0 (Or.inl rfl) (Or.inl (by ring))
        (Or.inl (by ring)) le_rfl).mono (by norm_num)
    · rw [eP]
      exact (ordGe_cubic ho hk hmo (n := 0) z0 m3 f1 f0 (Or.inl rfl) (Or.inl (zero_mul _))
        (Or.inl (by ring)) le_rfl).mono (by norm_num)

end Poly

section Main

variable {K : Type*} [Field K] [Algebra ℝ K] {D : K → K} {I : K}
  {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m h : K}

/-- `x, y ∈ F` when `F` contains `i`, `p = x + iy` and `r = x² + y² ≠ 0`
(`x = (p + r/p)/2`, `y = (p - r/p)/(2i)`). -/
theorem xy_mem_of [CharZero K] {F : IntermediateField ℝ K} (hI : I ^ 2 = -1)
    (hr : x ^ 2 + y ^ 2 ≠ 0) (hIF : I ∈ F) (hPF : x + I * y ∈ F) (hrF : x ^ 2 + y ^ 2 ∈ F) :
    x ∈ F ∧ y ∈ F := by
  have hPP : (x + I * y) * (x - I * y) = x ^ 2 + y ^ 2 := by linear_combination (-y ^ 2) * hI
  have hP0 : x + I * y ≠ 0 := fun h0 => hr (by rw [← hPP, h0, zero_mul])
  have hI0 : I ≠ 0 := fun h0 => by
    rw [h0] at hI
    norm_num at hI
  have hQ : (x ^ 2 + y ^ 2) * (x + I * y)⁻¹ = x - I * y := by
    rw [← hPP]
    field_simp
  constructor
  · have e : x = ((x + I * y) + (x ^ 2 + y ^ 2) * (x + I * y)⁻¹) / 2 := by
      rw [hQ]
      ring
    rw [e]
    exact div_mem (add_mem hPF (mul_mem hrF (inv_mem hPF))) (ofNat_mem F 2)
  · have e : y = ((x + I * y) - (x ^ 2 + y ^ 2) * (x + I * y)⁻¹) / (2 * I) := by
      rw [hQ]
      field_simp
      ring
    rw [e]
    exact div_mem (sub_mem hPF (mul_mem hrF (inv_mem hPF))) (mul_mem (ofNat_mem F 2) hIF)

/-- With a nonconstant forcing polynomial the elements `w`, `p = x + iy` and `m` are algebraically
dependent over `ℝ` (equivalently over `ℂ = ℝ(i)`). Use weights `2n, 5` for `h, m` in the
elimination polynomial at a place over `m = ∞` (`exists_puiseux_order`), and the order
argument `false_of_mixedOrder` (`deg h = 2n/5` and `V B/B = -x/(5y)` for `V = ip∂_p`, against
`deg h' ≤ max(b, n - b)`). -/
theorem IsMixedArcState.not_algebraicIndependent_wpm [hK : CharZero K]
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) :
    ¬AlgebraicIndependent ℝ ![w, x + I * y, m] := by
  intro hind
  obtain ⟨ord, ds, dt, dz, ho, hk, hmo, hcd, hch, hpart⟩ :=
    exists_puiseux_order hC.deriv hC.I_sq hC.deriv_I hind (hs.isAlgebraic_h hC.I_sq hy hr)
  have hD := hC.deriv
  have hI := hC.I_sq
  have hdt := hcd.derivT
  set k := IntermediateField.adjoin ℝ ({I, w, x + I * y} : Set K) with hk_def
  set F := IntermediateField.adjoin ℝ ({I, w, x + I * y, m, h} : Set K) with hF_def
  have hkF : k ≤ F := IntermediateField.adjoin.mono ℝ _ _ (by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    tauto)
  have hIk : I ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hwk : w ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hPk : x + I * y ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmF : m ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hhF : h ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hck : ∀ c : ℝ, algebraMap ℝ K c ∈ k := fun c => IntermediateField.algebraMap_mem k c
  have hrk : x ^ 2 + y ^ 2 ∈ k := by
    rw [hs.sys.energy]
    exact sub_mem (hck E) (mul_mem hwk (hck _))
  obtain ⟨hxk, hyk⟩ := xy_mem_of hI hr hIk hPk hrk
  have hIF := hkF hIk
  have hPF := hkF hPk
  have hyF := hkF hyk
  have hrF := hkF hrk
  have hk0 : ∀ c ∈ k, OrdGe ord c 0 := fun c hc => ordGe_of_mem hk hc
  -- transcendence of `m` and `w`
  have hm0 : m ≠ 0 := by simpa using hind.ne_zero 2
  have hwR : ∀ c : ℝ, w ≠ algebraMap ℝ K c := by
    intro c hc
    apply hind.transcendental 0
    simp only [Matrix.cons_val_zero]
    rw [hc]
    exact isAlgebraic_algebraMap c
  -- the forcing orders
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
  obtain ⟨n, hn1, hn3, hR0, hRo, hRW, hRM, hΦ⟩ := forcing_orders_of ho hk hm0 hmo hwk hs.w_ne
    (hck α) (hck β) (hck p₀) (hck p₁) (hck p₂) (hck p₃) (by norm_num) (by norm_num) hcase
  -- memberships of the coefficients
  have hδk : algebraMap ℝ K E * y + algebraMap ℝ K lam * (x ^ 2 + y ^ 2) / 2 ∈ k :=
    add_mem (mul_mem (hck E) hyk) (div_mem (mul_mem (hck lam) hrk) (ofNat_mem k 2))
  have hawk : 2 * w * x ∈ k := mul_mem (mul_mem (ofNat_mem k 2) hwk) hxk
  have hamk : 2 * y * w⁻¹ ∈ k := mul_mem (mul_mem (ofNat_mem k 2) hyk) (inv_mem hwk)
  have hIPk : I * (x + I * y) ∈ k := mul_mem hIk hPk
  have hc0k : 2 * y ^ 2 - w * algebraMap ℝ K 4⁻¹ - 2 * I * x * y ∈ k :=
    sub_mem (sub_mem (mul_mem (ofNat_mem k 2) (pow_mem hyk 2)) (mul_mem hwk (hck _)))
      (mul_mem (mul_mem (mul_mem (ofNat_mem k 2) hIk) hxk) hyk)
  have hRD : OrdGe ord (rForceW (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀)
      (algebraMap ℝ K p₁) (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m * (2 * w * x) +
      rForceM (algebraMap ℝ K α) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂)
        (algebraMap ℝ K p₃) w m * (2 * y * w⁻¹)) (-n) :=
    ho.ge_add ((ho.ge_mul hRW (hk0 _ hawk)).mono (by linarith))
      ((ho.ge_mul hRM (hk0 _ hamk)).mono (by linarith))
  -- `eq4` and `eqStar`
  have h4 : ((x ^ 2 + y ^ 2) * h +
      (algebraMap ℝ K E * y + algebraMap ℝ K lam * (x ^ 2 + y ^ 2) / 2)) * D h =
      (x ^ 2 + y ^ 2) * x * h ^ 2 + aOne (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y * h +
        aZero (algebraMap ℝ K g) (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y -
        rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
        (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m := by
    have e := hs.eq4
    simp only [dStar, lForce] at e
    linear_combination e
  have hstar : (x ^ 2 + y ^ 2) ^ 2 * D h ^ 2 + (x ^ 2 + y ^ 2) ^ 2 * y * h ^ 3 =
      psiQ2 (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y * h ^ 2 +
        psiQ1 (algebraMap ℝ K g) (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y * h +
        psiQ0 (algebraMap ℝ K g) (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y +
        (psiS1 (algebraMap ℝ K E) x y * h +
          psiS0 (algebraMap ℝ K E) (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y) * D h -
        (x ^ 2 + y ^ 2) * (rForceW (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀)
          (algebraMap ℝ K p₁) (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m * (2 * w * x) +
          rForceM (algebraMap ℝ K α) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂)
            (algebraMap ℝ K p₃) w m * (2 * y * w⁻¹)) -
        ((x ^ 2 + y ^ 2) * h + (algebraMap ℝ K E * y + algebraMap ℝ K lam * (x ^ 2 + y ^ 2) / 2)) *
          phiForce (algebraMap ℝ K α) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂) (algebraMap ℝ K p₃)
            w m := by
    have e := hs.eqStar
    simp only [psi, dStar] at e
    linear_combination e
  -- the chain rule
  have hDP : D (x + I * y) = I * (x + I * y) * h + (2 * y ^ 2 - w * algebraMap ℝ K 4⁻¹ -
      2 * I * x * y) := by
    rw [hD.add, hD.mul, hs.x_deriv, hs.y_deriv, hC.deriv_I]
    linear_combination (-y * h) * hI
  have hchain : D h = 2 * w * x * ds h + (I * (x + I * y) * h + (2 * y ^ 2 -
      w * algebraMap ℝ K 4⁻¹ - 2 * I * x * y)) * dt h + 2 * y * w⁻¹ * dz h := by
    rw [hch h hhF, hs.sys.w_deriv, hDP, hs.sys.m_deriv]
  -- `∂_t` kills `ℝ(w, m)`
  have hAF : IntermediateField.adjoin ℝ ({w, m} : Set K) ≤ F :=
    IntermediateField.adjoin.mono ℝ _ _ (by
      intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      tauto)
  have hkill : ∀ f ∈ IntermediateField.adjoin ℝ ({w, m} : Set K), dt f = 0 := by
    intro f hf
    refine hdt.eq_zero_of_mem_adjoin hAF ?_ hf
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with ha | ha
    · rw [ha]
      exact hcd.dt_s
    · rw [ha]
      exact hcd.dt_z
  have hwA : w ∈ IntermediateField.adjoin ℝ ({w, m} : Set K) :=
    IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmA : m ∈ IntermediateField.adjoin ℝ ({w, m} : Set K) :=
    IntermediateField.subset_adjoin ℝ _ (by simp)
  have hcA : ∀ c : ℝ, algebraMap ℝ K c ∈ IntermediateField.adjoin ℝ ({w, m} : Set K) :=
    fun c => IntermediateField.algebraMap_mem _ c
  have hdtr : dt (x ^ 2 + y ^ 2) = 0 := hkill _ (by
    rw [hs.sys.energy]
    exact sub_mem (hcA E) (mul_mem hwA (hcA _)))
  have hRA := rForce_mem (hcA α) (hcA β) (hcA p₀) (hcA p₁) (hcA p₂) (hcA p₃) hwA hmA
  have hdtR := hkill _ hRA
  have hRF := hAF hRA
  -- `∂_t y · (i p) = x`
  have e1 : y * (2 * I * (x + I * y)) = (x + I * y) ^ 2 - (x ^ 2 + y ^ 2) := by
    linear_combination y ^ 2 * hI
  have e2 := congrArg dt e1
  rw [hdt.mul _ hyF _ (mul_mem (mul_mem (ofNat_mem F 2) hIF) hPF),
    hdt.mul _ (mul_mem (ofNat_mem F 2) hIF) _ hPF, hdt.mul _ (ofNat_mem F 2) _ hIF, hdt.ofNat 2,
    hcd.dt_I, hcd.dt_t, hdt.sub (pow_mem hPF 2) hrF, hdt.sq hPF, hcd.dt_t, hdtr] at e2
  have hdty : dt y * (I * (x + I * y)) = x := by linear_combination e2 / 2
  have hIP0 : I * (x + I * y) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdty
    exact hx hdty.symm
  have hdty0 : dt y ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdty
    exact hx hdty.symm
  have hdtyo : ord (dt y) = 0 := by
    have e := ho.mul _ _ hdty0 hIP0
    rw [hdty, hk _ hxk hx, hk _ hIPk hIP0] at e
    linarith
  -- `∂_t N` for `N = y r² h⁵ + R²`
  have hNF : y * (x ^ 2 + y ^ 2) ^ 2 * h ^ 5 +
        (rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
          (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m) ^ 2 ∈ F :=
    add_mem (mul_mem (mul_mem hyF (pow_mem hrF 2)) (pow_mem hhF 5)) (pow_mem hRF 2)
  have hdtN : ∀ q, OrdGe ord (y * (x ^ 2 + y ^ 2) ^ 2 * h ^ 5 +
        (rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
          (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m) ^ 2) q →
      OrdGe ord (dt (y * (x ^ 2 + y ^ 2) ^ 2 * h ^ 5 +
        (rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
          (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m) ^ 2)) q := by
    intro q hq
    by_cases hN0 : y * (x ^ 2 + y ^ 2) ^ 2 * h ^ 5 +
        (rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
          (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m) ^ 2 = 0
    · rw [hN0, hdt.zero]
      exact OrdGe.zero q
    · rcases hq with hq | hq
      · exact absurd hq hN0
      · exact (hpart _ hNF hN0).2.1.mono hq
  have hdtNe : dt (y * (x ^ 2 + y ^ 2) ^ 2 * h ^ 5 +
        (rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
          (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m) ^ 2) =
      (x ^ 2 + y ^ 2) ^ 2 * h ^ 4 * (dt y * h + 5 * y * dt h) := by
    have hp5 := hdt.pow hhF 4
    norm_num at hp5
    rw [hdt.add _ (mul_mem (mul_mem hyF (pow_mem hrF 2)) (pow_mem hhF 5)) _ (pow_mem hRF 2),
      hdt.mul _ (mul_mem hyF (pow_mem hrF 2)) _ (pow_mem hhF 5), hdt.mul _ hyF _ (pow_mem hrF 2),
      hdt.sq hrF, hdtr, hdt.sq hRF, hdtR, hp5]
    ring
  exact false_of_mixedOrder ho hn1 hn3 hr (hk _ hrk hr) (hk0 _ hxk) hy (hk _ hyk hy) (hk0 _ hδk)
    (hk0 _ (aOne_mem (hck _) (hck _) hwk hxk hyk))
    (hk0 _ (aZero_mem (hck _) (hck _) (hck _) hwk hxk hyk)) hR0 hRo hRD hΦ
    (hk0 _ (psiQ2_mem (hck _) (hck _) hwk hxk hyk))
    (hk0 _ (psiQ1_mem (hck _) (hck _) (hck _) hwk hxk hyk))
    (hk0 _ (psiQ0_mem (hck _) (hck _) (hck _) hwk hxk hyk))
    (hk0 _ (psiS1_mem (hck _) hxk hyk))
    (hk0 _ (psiS0_mem (hck _) (hck _) (hck _) hwk hxk hyk)) h4 hstar hchain
    (hk0 _ hawk) (hk0 _ hamk) (hk0 _ hc0k) hIP0 (hk _ hIPk hIP0) (fun hh0 => hpart h hhF hh0)
    (fun hh0 => by rw [hh0]; exact hD.zero) hdty0 hdtyo (hk0 _ (ofNat_mem k 2))
    (hk 5 (ofNat_mem k 5) (by norm_num)) hdtN hdtNe

end Main

end QS.PeriodicMoment
