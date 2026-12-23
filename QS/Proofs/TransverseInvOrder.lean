module

public import QS.Proofs.TransverseInvAssemble
public import QS.Proofs.TransverseInvPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Compactness for the moving state via orders of the ambient differential field. A pole exists
for every element having nonzero derivative. The residue estimates will only be required at
orders trivial on the scalars. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField QS.TaylorField PowerSeries

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F]

structure Over (o : F → ℚ) : Prop extends IsOrder o where
  base : ∀ a : ℝ, a ≠ 0 → o (algebraMap ℝ F a) = 0

def Regular (u : F) : Prop := ∀ o : F → ℚ, Over o → OrdGe o u 0

theorem moving_pole [CharZero F] {D : F → F} (h : IsRealDeriv D) {u : F} (hu : D u ≠ 0) :
    ∃ o : F → ℚ, Over o ∧ o u = -1 := by
  have ht : Transcendental (constants h) u :=
    h.transcendental_of_deriv_ne_zero (fun _ ha => ha) hu
  obtain ⟨o,ho,hc,he⟩ := exists_isOrder_pole ht
  refine ⟨o,⟨ho,?_⟩,he⟩
  intro a ha
  exact hc (⟨_,h.const a⟩ : constants h)
    (fun e => ((map_ne_zero (algebraMap ℝ F)).mpr ha) (congrArg Subtype.val e))

theorem Regular.killed [CharZero F] {u : F} (hu : Regular u) {D : F → F}
    (h : IsRealDeriv D) : D u = 0 := by
  by_contra hn
  obtain ⟨o,ho,he⟩ := moving_pole h hn
  exact (hu o ho).false_of_exact (fun e => hn (by rw [e,h.zero])) he (by norm_num)

variable {o : F → ℚ}

theorem Over.ge (ho : Over o) (a : ℝ) : OrdGe o (algebraMap ℝ F a) 0 := by
  by_cases h : a = 0
  · rw [h,map_zero]; exact OrdGe.zero _
  · exact OrdGe.of_eq (ho.base a h)

theorem Over.real_zero (ho : Over o) {a : ℝ} {q : ℚ} (hq : 0 < q)
    (ha : OrdGe o (algebraMap ℝ F a) q) : a = 0 := by
  by_contra h
  exact ha.false_of_exact ((map_ne_zero _).mpr h) (ho.base _ h) hq

theorem Over.imaginary (ho : Over o) {a b : ℝ} {q : ℚ} {J : F}
    (hq : 0 < q) (hj : J ^ 2 = -1)
    (he : OrdGe o (algebraMap ℝ F a + algebraMap ℝ F b * J) q) : a = 0 ∧ b = 0 := by
  have j0 : J ≠ 0 := fun h => by rw [h] at hj; simp at hj
  have jo : o J = 0 := by
    have p := ho.pow j0 2
    rw [hj,ho.neg_one] at p
    norm_num at p
    linarith
  have hb := ho.ge_mul (ho.ge b) (OrdGe.of_eq jo)
  rw [add_zero] at hb
  have hx := ho.ge_mul he (ho.ge_sub (ho.ge a) hb)
  rw [add_zero] at hx
  have hz : a ^ 2 + b ^ 2 = 0 := by
    apply ho.real_zero hq
    rw [map_add,map_pow,map_pow, show (algebraMap ℝ F a)^2 + (algebraMap ℝ F b)^2 =
      (algebraMap ℝ F a + algebraMap ℝ F b * J) *
      (algebraMap ℝ F a - algebraMap ℝ F b * J) by
        linear_combination (algebraMap ℝ F b)^2 * hj]
    exact hx
  exact ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg a]⟩

/-- Only the real subalgebra of complex Laurent series is used for global
constants, so all the coefficients recovered by compactness are real. -/
abbrev LField := LaurentSeries ℂ

def realSeries : Subalgebra ℝ LField := toLaurent.range

theorem real_of_killed {x : LField} (hx : x ∈ realSeries)
    (h : LaurentSeries.derivative ℂ x = 0) :
    ∃ a : ℝ, x = algebraMap ℝ LField a := by
  obtain ⟨p,rfl⟩ := hx
  change LaurentSeries.derivative ℂ (realToLaurent p) = 0 at h
  rw [derivative_realToLaurent] at h
  have e := realToLaurent_injective (h.trans (map_zero realToLaurent).symm)
  have ep : p = C (constantCoeff p) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      have he := congrArg (coeff n) e
      rw [coeff_derivative, map_zero] at he
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [(mul_eq_zero.mp he).resolve_right hn, coeff_C]
      simp
  exact ⟨constantCoeff p, (congrArg toLaurent ep).trans (realToLaurent_algebraMap _)⟩

end

end QS.RankTransverse.V
