module

public import QS.Lib.ActiveClockFieldDifferentials
public import QS.Lib.ActiveClockFieldDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.CharP.IntermediateField

/-! Coefficient extraction by transcendental specialization. -/

public section

namespace QS.ActiveClock

open Cert RowLift Polynomial PressureRowModel

theorem support_bound {p : CPoly} {l : List ℕ} (h : orAll p < 256 ^ 38 ∧
    ∀ i : Fin 38, digit (orAll p) i ≠ 0 → i.val ∈ l)
    {i : ℕ} (hi : digit (orAll p) i ≠ 0) : i ∈ l := by
  by_cases hi' : i < 38
  · exact h.2 ⟨i, hi'⟩ hi
  have h0 := h.1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 256) (le_of_not_gt hi'))
  exact (hi (by simp [digit, Nat.div_eq_of_lt h0])).elim

theorem q_support {i : ℕ} (hi : digit (orAll jet_Q2_0) i ≠ 0) :
    i ∈ [0, 1, 2, 4, 5, 6, 7, 12, 13, 14, 19, 20, 25, 26, 27, 35, 37] :=
  support_bound (by decide +kernel) hi

theorem qxx_support {i : ℕ} (hi : digit (orAll qxx) i ≠ 0) :
    i ∈ [0, 1, 2, 4, 5, 6, 8, 12, 25, 27, 35, 37] :=
  support_bound (by decide +kernel) hi

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  {E A : IntermediateField F K}

/-- A polynomial lift of a vanishing row at a transcendental point vanishes identically. -/
theorem specialize {z : K} (hz : Transcendental E z) {p : CPoly} {y : ℕ → K}
    (he : Cert.eval y p = 0) {v : ℕ → E[X]}
    (hv : ∀ i, digit (orAll p) i ≠ 0 → aeval z (v i) = y i) : Cert.eval v p = 0 := by
  by_contra hn
  apply hz
  exact ⟨_, hn, by rw [map_eval, eval_match hv, he]⟩

/-- A choice of coefficients, required to agree only where the polynomial uses them. -/
theorem choose_coeff (E : IntermediateField F K) (y : ℕ → K) :
    ∃ v : ℕ → E, ∀ i, y i ∈ E → (v i : K) = y i := by
  classical
  refine ⟨fun i => if h : y i ∈ E then ⟨y i, h⟩ else 0, ?_⟩
  intro i hi
  simp [hi]

/-- The two free slots in Q₂ may hold c and ∂c/∂Y, respectively. -/
theorem x_specialize [CharZero F] {y : ℕ → K} {P R S c : K}
    (he : Cert.eval y jet_Q2_0 = 0) (ht : Transcendental E (y 4))
    (hp : P ∈ E) (hr : R ∈ E) (hs : S ∈ E) (hc : c ∈ E)
    (h₅ : y 5 = P + y 4) (h₆ : y 6 = R + y 4 ^ 2)
    (h₇ : y 7 = S + 2 * y 4 * (y 4 ^ 2 + c))
    (hm : ∀ i ∈ [0, 1, 2, 12, 13, 14, 19, 20, 25, 26, 27, 35, 37], y i ∈ E) :
    P = 0 ∧ Cert.eval (fun i => if i = 4 then 0 else if i = 5 then P else
      if i = 6 then R else if i = 8 then c else y i) qxx = 0 := by
  let u : ℕ → K := fun i => if i = 4 then 0 else if i = 5 then P else
      if i = 6 then R else if i = 7 then S else if i = 8 then c else y i
  obtain ⟨v, hv⟩ := choose_coeff E u
  have v4 : v 4 = 0 := Subtype.ext (hv 4 E.zero_mem)
  have v5 : (v 5 : K) = P := hv 5 hp
  have v6 : (v 6 : K) = R := hv 6 hr
  have v7 : (v 7 : K) = S := hv 7 hs
  have v8 : (v 8 : K) = c := hv 8 hc
  have vm : ∀ i ∈ [0, 1, 2, 12, 13, 14, 19, 20, 25, 26, 27, 35, 37], (v i : K) = y i := by
    intro i hi
    have hu : u i = y i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      unfold u
      split_ifs <;> first | rfl | omega
    rw [hv i (hu.symm ▸ hm i hi), hu]
  have hx : Cert.eval (xLift v) jet_Q2_0 = 0 := by
    apply specialize ht he
    intro i hi
    have hi' := q_support hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi' vm
    unfold xLift
    split
    · exact aeval_X _
    · rw [map_add, aeval_C, aeval_X, h₅, ← v5]; rfl
    · rw [map_add, map_pow, aeval_C, aeval_X, h₆, ← v6]; rfl
    · simp only [map_add, map_mul, map_ofNat, map_pow, aeval_C, aeval_X, h₇, ← v7, ← v8]
      rfl
    · rw [aeval_C]
      rename_i _ h4 h5 h6 h7
      simp only [show i ≠ 4 from h4, show i ≠ 5 from h5, show i ≠ 6 from h6, show i ≠ 7 from h7, false_or] at hi'
      exact vm i hi'
  obtain ⟨hP, hq⟩ := x_result v v4 hx
  refine ⟨by rw [← v5, hP]; rfl, ?_⟩
  have hq' := congrArg (algebraMap E K) hq
  rw [map_eval, map_zero] at hq'
  refine (eval_match (p := qxx) ?_).trans hq'
  intro i hi
  change _ = (v i : K)
  have hi' := qxx_support hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi' vm
  split_ifs with h₄ h₅' h₆' h₈
  · subst i; rw [v4]; rfl
  · subst i; exact v5.symm
  · subst i; exact v6.symm
  · subst i; exact v8.symm
  · exact (vm i (by omega)).symm

theorem y_specialize [CharZero F] {y : ℕ → K} {R c m : K}
    (he : Cert.eval y qxx = 0) (hr : R ∈ A) (hc : c ∈ A) (hm : m ∈ A)
    (h₆ : y 6 = R + m * y 12) (h₈ : y 8 = c + m * y 12)
    (ha : ∀ i ∈ [0, 1, 2, 4, 5, 25, 27, 35, 37], y i ∈ A) :
    IsAlgebraic A (y 12) := by
  by_contra ht
  let u : ℕ → K := fun i => if i = 6 then R else if i = 8 then c else if i = 9 then m else y i
  obtain ⟨v, hv⟩ := choose_coeff A u
  have v6 : (v 6 : K) = R := hv 6 hr
  have v8 : (v 8 : K) = c := hv 8 hc
  have v9 : (v 9 : K) = m := hv 9 hm
  apply y_result v
  apply specialize (E := A) (z := y 12) ht he
  intro i hi
  have hi' := qxx_support hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi' ha
  unfold yLift
  split
  · rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, h₆, ← v6, ← v9]; rfl
  · rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, h₈, ← v8, ← v9]; rfl
  · exact aeval_X _
  · rename_i _ h6 h8 h12
    simp only [show i ≠ 6 from h6, show i ≠ 8 from h8, show i ≠ 12 from h12, false_or] at hi'
    have hu : u i = y i := by
      unfold u
      split_ifs <;> first | rfl | omega
    rw [aeval_C]
    exact (hv i (hu.symm ▸ ha i hi')).trans hu

end QS.ActiveClock
