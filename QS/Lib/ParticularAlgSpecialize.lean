module

public import QS.Lib.ParticularAlgExpansion

/-! Laurent expansions with coefficients in a subalgebra and products of regular series. -/

@[expose] public section

namespace QS.ParticularAlg.Fast

open HahnSeries LaurentSeries WithZero

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {B : Subalgebra ℂ F} {f g : F⸨X⸩}

def Over (B : Subalgebra ℂ F) (f : F⸨X⸩) := ∀ i : ℤ, f.coeff i ∈ B

namespace Over

theorem mul (hf : Over B f) (hg : Over B g) : Over B (f*g) := by
  intro i
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hf _) (hg _)

theorem add (hf : Over B f) (hg : Over B g) : Over B (f+g) := by
  intro i
  rw [coeff_add]
  exact add_mem (hf _) (hg _)

theorem neg (hf : Over B f) : Over B (-f) := by
  intro i
  rw [coeff_neg]
  exact neg_mem (hf _)

theorem lift (c : ℂ) : Over B (algebraMap ℂ F⸨X⸩ c) := by
  intro i
  rw [constant_map, coeff_single]
  split
  · exact B.algebraMap_mem _
  · exact zero_mem B

theorem delta (hf : Over B f) {L : Derivation ℂ F F} (hl : ∀ a ∈ B, L a = 0) :
    Over B (Fast.delta L f) := by
  intro i
  rw [coeff_delta, hl _ (hf i), add_zero]
  exact mul_mem (intCast_mem _ i) (hf _)

end Over

def Regular (f : F⸨X⸩) := ∀ i : ℤ, i < 0 → f.coeff i = 0

namespace Regular

omit [Algebra ℂ F] in
theorem regular_iff : Regular f ↔ Valued.v f ≤ 1 := by
  have h := valuation_le_iff_coeff_lt_eq_zero F (D := 0) (f := f)
  rw [neg_zero, exp_zero] at h
  exact h.symm

omit [Algebra ℂ F] in
theorem add (hf : Regular f) (hg : Regular g) : Regular (f+g) := by
  intro i hi
  rw [coeff_add, hf i hi, hg i hi, add_zero]

omit [Algebra ℂ F] in
theorem mul (hf : Regular f) (hg : Regular g) : Regular (f*g) := by
  rw [regular_iff] at *
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le hf).trans hg

omit [Algebra ℂ F] in
theorem product (hf : Regular f) (hg : Regular g) :
    (f*g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [coeff_mul, Finset.sum_eq_single (0,0)]
  · rintro ⟨i,j⟩ hij h
    rw [Finset.mem_antidiagonal] at hij
    obtain ⟨hi,hj,he⟩ := hij
    simp only [HahnSeries.mem_support] at hi hj he
    exfalso
    exact h (by
      have h₁ : 0 ≤ i := le_of_not_gt fun e => hi (hf i e)
      have h₂ : 0 ≤ j := le_of_not_gt fun e => hj (hg j e)
      apply Prod.ext <;> simp only <;> omega)
  · intro h
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, zero_add, and_true] at h
    exact mul_eq_zero.mpr (not_and_or.mp h |>.imp not_not.mp not_not.mp)

end Regular

structure Good (B : Subalgebra ℂ F) (f : F⸨X⸩) : Prop where
  regular : Regular f
  over : Over B f

end

end QS.ParticularAlg.Fast
