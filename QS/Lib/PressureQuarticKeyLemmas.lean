module

public import QS.Lib.PressureQuarticSplit
import QS.Lib.CertSum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-! **Tables from their coefficients, and congruence through a total degree.**

- `keyChk t t' K`: for every key `(i, j)` of `K`, `eqvO (coeffO i j t) (coeffO i j t')`. A
  whole table comparison splits into comparisons of single coefficients (`repU_of_keyChk`),
  each a kernel evaluation that forces only the products and derivatives of its own key.
- `repU_of_keys`: a table whose coefficients of `u`-degree at most `a` (through total degree
  `n`) are those of `f` represents `f` modulo `u^(a+1)` (`RepU`); the entries of higher
  `u`-degree are absorbed into the witness `g` (`hiPoly`).
- `DegEq n f g`: equal coefficients through total degree `n`; preserved by sums, products and
  `Pressure.D` (coefficientwise, no smoothness needed); `RepU.congr_deg` transfers a
  representation through degree `n`.
- `scaleO m`: the table of `f / m`.

The equivalence check `eqvO` is justified by `rep_eqv`. -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput MvPolynomial

attribute [local semireducible] Rep

noncomputable section

/-- The coefficients of `t` and `t'` agree up to the scales and the guards, for every key of `K`. -/
def keyChk (t t' : OTab) (K : List (ℕ × ℕ)) : Bool := K.all fun k => eqvO (coeffO k.1 k.2 t) (coeffO k.1 k.2 t')

/-- The keys `(i, j)` with `i ≤ a` and `i + j ≤ n`. -/
def keysU (a n : ℕ) : List (ℕ × ℕ) :=
  (List.range (a + 1)).flatMap fun i => (List.range (n + 1 - i)).map fun j => (i, j)

/-- The scale times `m`: the table of `f / m` if `t` is that of `f`. -/
def scaleO (m : ℕ) : OTab → OTab := Option.map fun a => (a.1 * m, a.2)

/-- Agreement of all coefficients through total degree `n`. -/
def DegEq (n : ℕ) (f g : Pressure.Poly) : Prop := ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 ≤ n → f.coeff e = g.coeff e

/-- The entries of `T` of `u`-degree above `a`, as a polynomial with function coefficients. -/
def hiPoly (x : ℕ → ℝ → ℝ) (a : ℕ) (T : Table) : Pressure.Poly :=
  ((T.filter fun e => (fun i (_ : ℕ) => Nat.blt a i) e.1.1 e.1.2).map
    fun e => monomial (key e.1.1 e.1.2) (fun l => val x l e.2)).sum

section Sound

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {n a : ℕ} {f g : Pressure.Poly}

theorem mem_keysU {i j : ℕ} : (i, j) ∈ keysU a n ↔ i ≤ a ∧ i + j ≤ n := by
  simp only [keysU, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', hj', rfl, rfl⟩
    omega
  · rintro ⟨hi, hij⟩
    exact ⟨i, by omega, j, by omega, rfl, rfl⟩

theorem keyChk_mem {t t' : OTab} {K : List (ℕ × ℕ)} (h : keyChk t t' K = true) {k : ℕ × ℕ} (hk : k ∈ K) :
    eqvO (coeffO k.1 k.2 t) (coeffO k.1 k.2 t') = true := by
  unfold keyChk at h
  rw [List.all_eq_true] at h
  exact h k hk

theorem keyChk_append {t t' : OTab} {K K' : List (ℕ × ℕ)} :
    keyChk t t' (K ++ K') = (keyChk t t' K && keyChk t t' K') := by
  simp [keyChk, List.all_append]

theorem keyChk_of_subset {t t' : OTab} {K K' : List (ℕ × ℕ)} (hs : ∀ k ∈ K, k ∈ K')
    (h : keyChk t t' K' = true) : keyChk t t' K = true := by
  unfold keyChk at h ⊢
  rw [List.all_eq_true] at h ⊢
  exact fun k hk => h k (hs k hk)

theorem lookT_single (P : CPoly) : lookT [((0, 0), P)] 0 0 = P := by
  simp [lookT]

/-- The value identity of a represented coefficient. -/
theorem val_of_rep_coeffO {c : ℝ → ℝ} {i j n' N : ℕ} {T : Table}
    (h : Rep x J n' (Pressure.axial c) (coeffO i j (some (N, T)))) :
    ∀ l ∈ J, (N : ℝ) * c l = val x l (lookT T i j) := by
  intro l hl
  have h' : Rep x J n' (Pressure.axial c) (some (N, [((0, 0), lookT T i j)])) := h
  have h0 := h' l hl 0 0 (by omega)
  rw [coeff_C_mul, coeff_evl, coeff_tpoly, lookT_single] at h0
  have e : (Pressure.axial c).coeff (key 0 0) = c := by
    have hk : key 0 0 = 0 := by simp [key]
    rw [hk, Pressure.axial, coeff_zero_C]
  rw [e] at h0
  exact h0

theorem evl_hiPoly (l : ℝ) (T : Table) :
    evl l (hiPoly x a T) = tpoly x l (T.filter fun e => (fun i (_ : ℕ) => Nat.blt a i) e.1.1 e.1.2) := by
  simp only [hiPoly, tpoly, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp [evl, map_monomial]

theorem coeff_hiPoly (l : ℝ) (T : Table) (i j : ℕ) :
    (hiPoly x a T).coeff (key i j) l = if a < i then val x l (lookT T i j) else 0 := by
  rw [← coeff_evl, evl_hiPoly, coeff_tpoly_filter (fun i (_ : ℕ) => Nat.blt a i), coeff_tpoly]
  by_cases h : a < i
  · simp [h, Nat.blt_eq.mpr h]
  · have : Nat.blt a i = false := by
      cases hb : Nat.blt a i
      · rfl
      · exact absurd (Nat.blt_eq.mp hb) h
    simp [h, this]

/-- **A table from its low coefficients.** -/
theorem repU_of_keys {N : ℕ} {T : Table} (hN : N ≠ 0)
    (h : ∀ i j, i ≤ a → i + j ≤ n → ∀ l ∈ J, (N : ℝ) * f.coeff (key i j) l = val x l (lookT T i j)) :
    RepU x J n a f (some (N, T)) := by
  refine ⟨lowU a f + C (fun _ => (N : ℝ)⁻¹) * hiPoly x a T, fun e he => ?_, fun l hl i j hij => ?_⟩
  · have hz : (hiPoly x a T).coeff e = 0 := by
      funext l
      rw [← key_eq e, coeff_hiPoly, if_neg (by omega)]
      rfl
    rw [coeff_add', coeff_C_mul, hz, mul_zero, add_zero, coeff_lowU, if_pos (by omega)]
  · rw [coeff_C_mul, coeff_evl, coeff_tpoly, coeff_add', coeff_C_mul, Pi.add_apply, Pi.mul_apply,
      coeff_hiPoly, coeff_lowU, key_apply0]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    by_cases hi : i ≤ a
    · rw [if_pos hi, if_neg (by omega), mul_zero, add_zero]
      exact h i j hi hij l hl
    · rw [if_neg hi, if_pos (by omega), Pi.zero_apply, zero_add, ← mul_assoc, mul_inv_cancel₀ hN', one_mul]

/-- **A table from keyed comparisons.** -/
theorem repU_of_keyChk (hG : Guards x J) {t : OTab} {N : ℕ} {T : Table} (h : RepU x J n a f t) (hN : N ≠ 0)
    (hk : keyChk t (some (N, T)) (keysU a n) = true) : RepU x J n a f (some (N, T)) :=
  repU_of_keys hN fun i j hi hij =>
    val_of_rep_coeffO (rep_eqv hG (repU_coeff (n' := 0) h hi hij) (keyChk_mem hk (mem_keysU.2 ⟨hi, hij⟩)))

/-- A homogeneous polynomial of degree `m` from its checked coefficients `(i, m - i)`, `i ≤ a`, and a table
without entries at the other keys. -/
theorem repU_of_hom {m N : ℕ} {T : Table} (hN : N ≠ 0) (hf : ∀ i j, i + j ≠ m → f.coeff (key i j) = 0)
    (hE : (keysU a n).all (fun k => Nat.beq (k.1 + k.2) m || isNil (lookT T k.1 k.2)) = true)
    (hk : ∀ i, i ≤ a → i ≤ m → ∀ l ∈ J, (N : ℝ) * f.coeff (key i (m - i)) l = val x l (lookT T i (m - i))) :
    RepU x J n a f (some (N, T)) := by
  refine repU_of_keys hN fun i j hi hij l hl => ?_
  by_cases hm : i + j = m
  · have hj : j = m - i := by omega
    subst hj
    exact hk i hi (by omega) l hl
  · rw [hf i j hm]
    rw [List.all_eq_true] at hE
    have h1 := hE (i, j) (mem_keysU.2 ⟨hi, hij⟩)
    have hb : Nat.beq (i + j) m = false := by
      cases hb : Nat.beq (i + j) m
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hm
    rw [hb, Bool.false_or] at h1
    rw [isNil_eq_true h1, val_nil]
    simp

theorem rep_scaleO {m n' : ℕ} (hm : m ≠ 0) {c : ℝ → ℝ} {t : OTab} (h : Rep x J n' (Pressure.axial c) t) :
    Rep x J n' (Pressure.axial fun l => c l / m) (scaleO m t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  intro l hl i j hij
  have h0 := h l hl i j hij
  show (C ((N * m : ℕ) : ℝ) * evl l (Pressure.axial fun l => c l / m)).coeff (key i j) = _
  rw [← h0, coeff_C_mul, coeff_C_mul, coeff_evl, coeff_evl, Pressure.axial, Pressure.axial, coeff_C, coeff_C]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  split_ifs
  · push_cast
    field_simp
  · simp

/-! ### Congruence through a total degree -/

theorem DegEq.refl (n : ℕ) (f : Pressure.Poly) : DegEq n f f := fun _ _ => rfl

theorem DegEq.symm (h : DegEq n f g) : DegEq n g f := fun e he => (h e he).symm

theorem DegEq.mono {n' : ℕ} (h : DegEq n f g) (hn : n' ≤ n) : DegEq n' f g := fun e he => h e (by omega)

theorem DegEq.add {f' g' : Pressure.Poly} (h₁ : DegEq n f g) (h₂ : DegEq n f' g') : DegEq n (f + f') (g + g') :=
  fun e he => by rw [coeff_add', coeff_add', h₁ e he, h₂ e he]

theorem DegEq.neg (h : DegEq n f g) : DegEq n (-f) (-g) := fun e he => by rw [coeff_neg, coeff_neg, h e he]

theorem DegEq.sub {f' g' : Pressure.Poly} (h₁ : DegEq n f g) (h₂ : DegEq n f' g') : DegEq n (f - f') (g - g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

theorem DegEq.mul {f' g' : Pressure.Poly} (h₁ : DegEq n f g) (h₂ : DegEq n f' g') : DegEq n (f * f') (g * g') :=
  fun e he => by
    classical
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_antidiagonal] at hc
    have h0 : c.1 0 + c.2 0 = e 0 := by rw [← hc]; rfl
    have h1 : c.1 1 + c.2 1 = e 1 := by rw [← hc]; rfl
    rw [h₁ c.1 (by omega), h₂ c.2 (by omega)]

theorem DegEq.D (h : DegEq n f g) : DegEq n (Pressure.D f) (Pressure.D g) := fun e he => by
  rw [coeff_D_any, coeff_D_any, h e he]

/-- A polynomial with no coefficients through degree `n` is congruent to `0`. -/
theorem DegEq.add_zero (h : ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 ≤ n → g.coeff e = 0) : DegEq n (f + g) f :=
  fun e he => by rw [coeff_add', h e he, _root_.add_zero]

/-- **Transfer** of a representation modulo `u^(a+1)` through degree `n`. -/
theorem RepU.congr_deg {t : OTab} (h : RepU x J n a f t) (hd : DegEq n f g) : RepU x J n a g t := by
  obtain ⟨g', hu, hr⟩ := h
  refine ⟨g' + (g - f), fun e he => ?_, ?_⟩
  · rw [coeff_add', coeff_sub, hu e he]
    ring
  · rcases t with _ | ⟨N, T⟩
    · trivial
    intro l hl i j hij
    have h0 := hr l hl i j hij
    rw [coeff_C_mul, coeff_evl] at h0 ⊢
    rw [coeff_add', coeff_sub, hd (key i j) (by rw [key_apply0, key_apply1]; exact hij)]
    simpa using h0

end Sound

end

end QS.PressureQuartic
