module

public import QS.Lib.MomentFieldCoefficientMinpoly
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three one-variable coefficient equations

Setting as in `MomentFieldCoefficientRational`: `D` a derivation of `F ⊇ ℝ` (`IsRealDeriv`),
`k` an intermediate field killed by `D`, `D r = 1`; "algebraic" means algebraic over `k(r)`.
Primes denote `D`. The proof of `false_of_place_mw` uses the following three facts.

* (i) `IsRealDeriv.sq_eq_of_mul_deriv_deriv`: if `r G G'' = c ∈ k`, then `c = 0` or
  `G² = -4 c r` for algebraic `G`. With `q = G²/r` and `H = r G'² - G G'` one has
  `q H' = c q'`. If `q' ≠ 0`, `q` is a coordinate (`δ = D/q'`), `H` is algebraic over `k(q)`
  and `q δH = c`, so `c = 0` by (ii). If `q' = 0`, `G² = q r` and the equation gives
  `q = -4c`.
* (ii) `IsRealDeriv.const_eq_zero_of_isAlgebraic` (file `MomentFieldCoefficientMinpoly`): if
  `r f' = c ∈ k`, then `c = 0` (no algebraic `f` with `f_r = c/r`, `c ≠ 0`).
* (iii) `IsRealDeriv.eq_zero_of_euler`: `𝓛 B = (r B + r² B')' - B/2 = 0` forces `B = 0`.
  Route: `𝓛 = (θ + 1 - κ)(θ + 1 + κ)`, `θ = r d/dr`, `κ = √2/2`, and an algebraic `C ≠ 0` with
  `θ C = λ C`, `λ ∈ k`, has `λ ∈ ℚ` (`exists_rat_of_isAlgebraic`); `-1 ± √2/2 ∉ ℚ`.
  `IsRealDeriv.eq_of_euler_eq` gives uniqueness; `euler_linear` the solution `32e - 32r/7` of
  `𝓛 B = 16(e - r)` (equivalently `𝓛 B₀ = 4w` for `e = E` and `w = 4(E - r)`).
-/

@[expose] public section

namespace QS.MomentField

variable {F : Type*} [Field F] [Algebra ℝ F] {D : F → F} {k : IntermediateField ℝ F}

/-- `n √2` is not an integer for `n ≥ 1`. -/
theorem natCast_mul_sqrt_two_ne_intCast {n : ℕ} (hn : 0 < n) (a : ℤ) :
    (n : ℝ) * Real.sqrt 2 ≠ a := by
  intro h
  apply irrational_sqrt_two
  refine ⟨(a : ℚ) / n, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  rw [div_eq_iff hn', ← h]
  ring

/-- `κ = √2/2` in `F`: `κ² = 1/2`. -/
theorem sqrt_two_half_sq : (algebraMap ℝ F (Real.sqrt 2 / 2)) ^ 2 = 1 / 2 := by
  have h : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← map_pow, h, map_div₀, map_one, map_ofNat]

/-- `n (κ + s) ∉ ℤ` for `n ≥ 1`, `s ∈ ℤ`, `κ = ±√2/2`. -/
theorem natCast_mul_sqrt_two_half_ne {n : ℕ} (hn : 0 < n) (ε s m : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (n : F) * (algebraMap ℝ F (ε * (Real.sqrt 2 / 2)) + s) ≠ m := by
  intro h
  have h' : (n : ℝ) * (ε * (Real.sqrt 2 / 2) + s) = m := by
    apply (algebraMap ℝ F).injective
    simpa using h
  rcases hε with rfl | rfl
  · exact natCast_mul_sqrt_two_ne_intCast hn (2 * (m - n * s))
      (by push_cast; linear_combination 2 * h')
  · exact natCast_mul_sqrt_two_ne_intCast hn (-2 * (m - n * s))
      (by push_cast; linear_combination -2 * h')

/-- `r` and `k` lie in the algebraic closure of `k(r)`, which is `D`-stable. -/
theorem IsRealDeriv.algebraicClosure_data [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) :
    (∀ y ∈ algebraicClosure (IntermediateField.adjoin k {r}) F,
        D y ∈ algebraicClosure (IntermediateField.adjoin k {r}) F) ∧
      r ∈ algebraicClosure (IntermediateField.adjoin k {r}) F ∧
      ∀ c ∈ k, c ∈ algebraicClosure (IntermediateField.adjoin k {r}) F := by
  obtain ⟨hM, hrM, hkM⟩ := hD.adjoin_data hk hr
  set M := IntermediateField.adjoin k {r}
  have hML : ∀ y ∈ M, y ∈ algebraicClosure M F := fun y hy => by
    simpa using IntermediateField.algebraMap_mem (algebraicClosure M F) (⟨y, hy⟩ : M)
  exact ⟨fun y hy => hD.deriv_mem_algebraicClosure hM hy, hML r hrM, fun c hc => hML c (hkM c hc)⟩

/-- **(iii) No algebraic kernel of `𝓛`.** If `B` is algebraic over `k(r)` and
`(r B + r² B')' - B/2 = 0`, then `B = 0` (the indicial roots `-1 ± √2/2` are irrational). -/
theorem IsRealDeriv.eq_zero_of_euler [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {B : F}
    (hB : IsAlgebraic (IntermediateField.adjoin k {r}) B)
    (h : D (r * B + r ^ 2 * D B) - B / 2 = 0) : B = 0 := by
  obtain ⟨hL, hrL, hkL⟩ := hD.algebraicClosure_data hk hr
  set M := IntermediateField.adjoin k {r}
  have hBL : B ∈ algebraicClosure M F := mem_algebraicClosure_iff.mpr hB
  set κ : F := algebraMap ℝ F (Real.sqrt 2 / 2) with hκ
  have hκ2 : κ ^ 2 = 1 / 2 := sqrt_two_half_sq
  have hκk : κ ∈ k := IntermediateField.algebraMap_mem k _
  have hDκ : D κ = 0 := hD.const _
  rw [hD.add, hD.mul, hD.mul, hD.sq, hr] at h
  -- `C₁ = (θ + 1 + κ) B` satisfies `θ C₁ = (κ - 1) C₁`
  set C₁ := r * D B + (1 + κ) * B with hC₁
  have hC₁L : C₁ ∈ algebraicClosure M F :=
    add_mem (mul_mem hrL (hL _ hBL)) (mul_mem (add_mem (one_mem _) (hkL _ hκk)) hBL)
  have hθ : r * D C₁ = (κ - 1) * C₁ := by
    rw [hC₁, hD.add, hD.mul, hD.mul, hD.add, hD.one, hDκ, hr]
    linear_combination h - B * hκ2
  by_cases hC0 : C₁ = 0
  · -- `θ B = -(1 + κ) B`
    by_contra hB0
    have hθB : r * D B = (-1 * κ + (-1 : ℤ)) * B := by
      push_cast
      linear_combination hC0
    obtain ⟨n, m, hn, hnm⟩ := hD.exists_rat_of_isAlgebraic hk hr hB hB0
      (sub_mem (neg_mem (by simpa using hκk)) (one_mem k) |> fun h => by
        simpa [sub_eq_add_neg] using h) hθB
    exact natCast_mul_sqrt_two_half_ne (F := F) hn (-1) (-1) m (Or.inr rfl)
      (by rw [← hnm]; simp [hκ])
  · obtain ⟨n, m, hn, hnm⟩ := hD.exists_rat_of_isAlgebraic hk hr
      (mem_algebraicClosure_iff.mp hC₁L) hC0 (sub_mem hκk (one_mem k)) hθ
    exact (natCast_mul_sqrt_two_half_ne (F := F) hn 1 (-1) m (Or.inl rfl)
      (by rw [← hnm]; simp [hκ, sub_eq_add_neg])).elim

/-- **Uniqueness for `𝓛`.** Two algebraic solutions of `𝓛 B = ρ` coincide. -/
theorem IsRealDeriv.eq_of_euler_eq [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {B₁ B₂ : F}
    (hB₁ : IsAlgebraic (IntermediateField.adjoin k {r}) B₁)
    (hB₂ : IsAlgebraic (IntermediateField.adjoin k {r}) B₂)
    (h : D (r * B₁ + r ^ 2 * D B₁) - B₁ / 2 = D (r * B₂ + r ^ 2 * D B₂) - B₂ / 2) :
    B₁ = B₂ := by
  have hsub : B₁ - B₂ ∈ algebraicClosure (IntermediateField.adjoin k {r}) F :=
    sub_mem (mem_algebraicClosure_iff.mpr hB₁) (mem_algebraicClosure_iff.mpr hB₂)
  have e : r * (B₁ - B₂) + r ^ 2 * D (B₁ - B₂) =
      (r * B₁ + r ^ 2 * D B₁) - (r * B₂ + r ^ 2 * D B₂) := by
    rw [hD.sub]
    ring
  have := hD.eq_zero_of_euler hk hr (mem_algebraicClosure_iff.mp hsub) (by
    rw [e, hD.sub]
    linear_combination h)
  exact sub_eq_zero.mp this

/-- The algebraic solution of `𝓛 B = 16(e - r)` (`= 4w` for `w = 4(E - r)`), `e` a
constant, is `B = 32 e - 32 r / 7`. -/
theorem IsRealDeriv.euler_linear [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {e : F} (he : e ∈ k) {B : F}
    (hB : IsAlgebraic (IntermediateField.adjoin k {r}) B)
    (h : D (r * B + r ^ 2 * D B) - B / 2 = 16 * (e - r)) : B = 32 * e - 32 * r / 7 := by
  obtain ⟨hL, hrL, hkL⟩ := hD.algebraicClosure_data hk hr
  have hDe := hk e he
  have hB' : IsAlgebraic (IntermediateField.adjoin k {r}) (32 * e - 32 * r / 7) := by
    refine mem_algebraicClosure_iff.mp (sub_mem (mul_mem ?_ (hkL e he)) (div_mem
      (mul_mem ?_ hrL) ?_)) <;>
    · exact hkL _ (by simp)
  have h32 : D (32 : F) = 0 := hD.ofNat 32
  have h7 : D (7 : F) = 0 := hD.ofNat 7
  have h7' : (7 : F) ≠ 0 := by norm_num
  have hDB : D (32 * e - 32 * r / 7) = -32 / 7 := by
    rw [hD.sub, hD.mul, hD.div h7', hD.mul, h32, h7, hDe, hr]
    ring
  have hc : D (-32 / 7 : F) = 0 := by
    rw [hD.div h7', hD.neg, h32, h7]
    ring
  refine hD.eq_of_euler_eq hk hr hB hB' ?_
  rw [h, hDB, hD.add, hD.mul, hD.mul, hD.sq, hr, hDB, hc]
  ring

/-- **(i) The square-root alternative.** If `G` is algebraic over `k(r)` and `r G G'' = c ∈ k`,
then `c = 0` or `G² = -4 c r`. -/
theorem IsRealDeriv.sq_eq_of_mul_deriv_deriv [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {G : F}
    (hG : IsAlgebraic (IntermediateField.adjoin k {r}) G) {c : F} (hc : c ∈ k)
    (h : r * G * D (D G) = c) : c = 0 ∨ G ^ 2 = -4 * c * r := by
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  right
  have hG0 : G ≠ 0 := by
    rintro rfl
    apply hc0
    rw [← h, mul_zero, zero_mul]
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [hD.zero] at hr
    exact zero_ne_one hr
  set G' := D G with hG'
  set G'' := D G' with hG''
  set q := G ^ 2 / r with hq
  set H := r * G' ^ 2 - G * G' with hH
  have hDq : D q = (2 * G * G' * r - G ^ 2) / r ^ 2 := by
    rw [hq, hD.div hr0, hD.sq, hr]
    ring
  have hDH : D H = 2 * r * G' * G'' - G * G'' := by
    rw [hH, hD.sub, hD.mul, hD.sq, hD.mul, hr]
    ring
  have hqH : q * D H = c * D q := by
    rw [← h, hDq, hDH, hq]
    field_simp
  by_cases hq0 : D q = 0
  · have e1 : G ^ 2 = q * r := by
      rw [hq]
      field_simp
    have e2 : 2 * G * G' = q := by
      have := congrArg D e1
      rw [hD.sq, hD.mul, hq0, hr] at this
      linear_combination this
    have e3 : G' * G' + G * G'' = 0 := by
      have := congrArg D e2
      rw [hD.mul, hD.mul, hD.ofNat, hq0] at this
      linear_combination this / 2
    have e4 : G = 2 * G' * r :=
      mul_left_cancel₀ hG0 (by linear_combination e1 - r * e2)
    rw [← h]
    linear_combination (G + 2 * G' * r) * e4 + 4 * r ^ 2 * e3
  · exfalso
    apply hc0
    -- `q` is a coordinate for `δ = D / D q`
    let δ : F → F := fun f => D f / D q
    have hδ : ∀ f, δ f = D f / D q := fun f => rfl
    have hδD : IsRealDeriv δ :=
      { add := fun a b => by rw [hδ, hδ, hδ, hD.add, add_div]
        mul := fun a b => by rw [hδ, hδ, hδ, hD.mul]; ring
        const := fun a => by rw [hδ, hD.const, zero_div] }
    have hδk : ∀ c ∈ k, δ c = 0 := fun c hc => by rw [hδ, hk c hc, zero_div]
    have hδq : δ q = 1 := by rw [hδ, div_self hq0]
    obtain ⟨hL, hrL, hkL⟩ := hD.algebraicClosure_data hk hr
    set M := IntermediateField.adjoin k {r}
    have hGL : G ∈ algebraicClosure M F := mem_algebraicClosure_iff.mpr hG
    have hG'L : G' ∈ algebraicClosure M F := hL _ hGL
    have hqL : q ∈ algebraicClosure M F := div_mem (pow_mem hGL 2) hrL
    have hHL : H ∈ algebraicClosure M F :=
      sub_mem (mul_mem hrL (pow_mem hG'L 2)) (mul_mem hGL hG'L)
    have hqt : Transcendental k q := hD.transcendental_of_deriv_ne_zero hk hq0
    have hrq := isAlgebraic_adjoin_swap hqt (mem_algebraicClosure_iff.mp hqL)
    have hHq := isAlgebraic_adjoin_trans hrq (mem_algebraicClosure_iff.mp hHL)
    refine hδD.const_eq_zero_of_isAlgebraic hδk hδq hHq hc ?_
    rw [hδ, mul_div_assoc', div_eq_iff hq0, hqH]

end QS.MomentField
