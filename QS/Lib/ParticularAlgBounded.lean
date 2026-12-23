module

public import QS.Lib.ParticularAlgResidues
public import QS.Lib.ParticularAlgDeriv
public import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a place over k = 0, an algebraic function with bounded Euler
logarithmic derivative of nonnegative real residue cannot have a pole.
It suffices that a unit times the logarithmic derivative and the unit
itself admit the stable residues of ParticularAlgResidues. -/

public section

namespace QS.ParticularAlg

open LaurentSeries Polynomial

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Germ Γ} {D : Derivation ℂ Germ Germ} {k z A B : Germ}

/-- Extend the place k = 0 to the ambient field. -/
theorem over_zero_field (F : Type) [Field F] [Algebra F Germ] (ht : Transcendental F k) :
    ∃ V : ValuationSubring Germ, (∀ c : F, V.valuation (algebraMap F Germ c) ≤ 1) ∧
      V.valuation k < 1 := by
  let R := (aeval k : F[X] →ₐ[F] Germ).toRingHom.range
  let t : R := ⟨k, X, aeval_X k⟩
  have ht' : ¬ IsUnit t := by
    intro h
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨p, hp⟩ := u.property
    change aeval k p = (u : Germ) at hp
    have he : X * p = 1 := by
      apply transcendental_iff_injective.mp ht
      rw [map_mul, aeval_X, hp, map_one]
      exact congrArg Subtype.val hu
    have := congrArg (eval 0) he
    simp at this
  have h := (Ideal.span ({t} : Set R)).image_subset_nonunits_valuationSubring
    (mt Ideal.span_singleton_eq_top.mp ht')
  obtain ⟨V, hV, hI⟩ := h
  refine ⟨V, fun c => (V.valuation_le_one_iff _).mpr (hV ⟨C c, aeval_C k c⟩),
    V.mem_nonunits_iff.mp (hI ⟨t, Ideal.subset_span rfl, rfl⟩)⟩

theorem over_zero (ht : Transcendental ℂ k) :
    ∃ V : ValuationSubring Germ, (∀ c : ℂ, V.valuation (algebraMap ℂ Germ c) ≤ 1) ∧
      V.valuation k < 1 := by
  exact over_zero_field ℂ ht

private theorem log_pow (x H : Germ) (h : A * D x = H * x) (n : ℕ) :
    A * D (x ^ n) = algebraMap ℂ Germ (n : ℂ) * H * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D.leibniz, smul_eq_mul, smul_eq_mul, Nat.cast_succ, map_add, map_one]
    linear_combination x^n * h + x * ih

private theorem log_product (hk : D k = k) (hz : A * D z = B * z) (m n : ℕ) :
    A * D (k^m * z^n) =
      (algebraMap ℂ Germ (m : ℂ) * A + algebraMap ℂ Germ (n : ℂ) * B) * (k^m * z^n) := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination z^n * log_pow (D := D) (A := A) k A (by rw [hk]) m +
    k^m * log_pow z B hz n

private theorem rates_strict {u w : Γ} (hu : 0 < u) (hu' : u < 1) (hw : 1 < w)
    {m n m' n' : ℕ} (he : u^m * w^n = u^m' * w^n') (h : n < n') :
    m < m' := by
  by_contra! hm
  have h₁ := (pow_right_strictAnti₀ hu hu').antitone hm
  have h₂ := pow_lt_pow_right₀ hw h
  exact (ne_of_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h₁ h₂ zero_le (pow_pos hu _))) he

private theorem separate {u w : Γ} (hu : 0 < u) (hu' : u < 1) (hw : 1 < w)
    {b : ℂ} (hb : 0 ≤ b.re) {i j : Fin 2 →₀ ℕ} (hij : i ≠ j)
    (he : u^(i 0) * w^(i 1) = u^(j 0) * w^(j 1)) :
    (i 0 : ℂ) * 1 + (i 1 : ℂ) * b ≠ (j 0 : ℂ) * 1 + (j 1 : ℂ) * b := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr
  rcases lt_trichotomy (i 1) (j 1) with hlt | heq | hgt
  · have h₁ : (i 0 : ℝ) < j 0 := by exact_mod_cast rates_strict hu hu' hw he hlt
    have h₂ : (i 1 : ℝ) ≤ j 1 := by exact_mod_cast hlt.le
    linarith [mul_le_mul_of_nonneg_right h₂ hb]
  · rw [heq] at hr
    have h₀ : i 0 = j 0 := by exact_mod_cast add_right_cancel hr
    exact hij (Finsupp.ext fun l => by fin_cases l <;> assumption)
  · have h₁ : (j 0 : ℝ) < i 0 := by exact_mod_cast rates_strict hu hu' hw he.symm hgt
    have h₂ : (j 1 : ℝ) ≤ i 1 := by exact_mod_cast hgt.le
    linarith [mul_le_mul_of_nonneg_right h₂ hb]

theorem bounded_of_log {b : ℂ} (hb : 0 ≤ b.re)
    (hv : ∀ c : ℂ, v (algebraMap ℂ Germ c) ≤ 1) (hk : v k < 1) (hk0 : k ≠ 0)
    (hD : D k = k) (hz : A * D z = B * z) (hA : Res D v A 1) (hB : Res D v B b)
    (halg : IsAlgebraic (IntermediateField.adjoin ℂ {k}) z) : v z ≤ 1 := by
  by_contra! hp
  have hz0 := v.pos_iff.mp (lt_trans zero_lt_one hp)
  let x : Fin 2 → Germ := ![k, z]
  have hai : AlgebraicIndependent ℂ x := by
    apply algebraicIndependent_iff.mpr
    intro p he
    by_contra hn
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at he
    let u (i : Fin 2 →₀ ℕ) := k^(i 0) * z^(i 1)
    have hu : ∀ i : Fin 2 →₀ ℕ, (∏ j, x j ^ i j) = u i := by
      intro i
      simp [Fin.prod_univ_two, x, u]
    simp only [hu] at he
    obtain ⟨i, hi, hm⟩ := Finset.exists_max_image p.support (fun i => v (u i))
      (MvPolynomial.support_nonempty.mpr hn)
    have hu0 : u i ≠ 0 := mul_ne_zero (pow_ne_zero _ hk0) (pow_ne_zero _ hz0)
    refine tied_rate (u := u) hi hm hu0 hv hA
      (fun j => ((Res.const (j 0 : ℂ)).mul hA).add ((Res.const (j 1 : ℂ)).mul hB))
      (fun _ => log_product hD hz _ _) ?_ (MvPolynomial.mem_support_iff.mp hi) he
    intro j _ hji hval
    apply separate (v.pos_iff.mpr hk0) hk hp hb hji
    simpa only [u, map_mul, map_pow] using hval
  have h := hai.transcendental_adjoin (show (1 : Fin 2) ∉ ({0} : Set (Fin 2)) by simp)
  rw [Set.image_singleton, ← IntermediateField.transcendental_adjoin_iff] at h
  exact h halg

end QS.ParticularAlg
