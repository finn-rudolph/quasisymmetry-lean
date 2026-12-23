module

public import QS.Lib.IndependentClockDimensionLie
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import QS.Lib.ShellCutCheck
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! The finite calculation for the eight-point section. Use the ten jets (quartic through ninth
derivative), with the doubled vector field. Only after differentiation impose b = x + v. The
five remaining slots in order are x, u, v, a, s. -/

@[expose] public section

namespace QS.IndependentClock.Shell.Direction

open MvPolynomial Pole.Formula

noncomputable section

def slots {R : Type*} [CommRing R] (x u v a b s : R) : ℕ → R
  | 4 => x
  | 5 => u
  | 12 => v
  | 40 => a
  | 41 => b
  | 42 => s
  | _ => 0

abbrev Cut := MvPolynomial (Fin 5) ℚ

def weight (i : Fin 5) : ℕ := if i = 4 then 2 else 1

def cutJet (n : Fin 10) : Cut :=
  value (slots (X 0) (X 1) (X 2) (X 3) (X 0 + X 2) (X 4)) (Lie.jet n.val)

def rest {R : Type*} [CommRing R] [Algebra ℚ R] (c : Fin 8 → ℚ) (x u v a s : R) : R :=
  algebraMap ℚ R (c 0) * a^15 + algebraMap ℚ R (c 1) * a^13 * s +
  algebraMap ℚ R (c 2) * u^15 + algebraMap ℚ R (c 3) * u^14 * v +
  algebraMap ℚ R (c 4) * x^15 + algebraMap ℚ R (c 5) * x^14 * u +
  algebraMap ℚ R (c 6) * x^14 * a + algebraMap ℚ R (c 7) * x^13 * u^2

open CutTest

private def y : ℕ → Cut
  | 0 => X 0
  | 1 => X 1
  | 2 => X 2
  | 3 => X 3
  | 4 => X 4
  | 5 => X 0 + X 2
  | _ => 0

private theorem chart :
    y ∘ slot = slots (X 0) (X 1) (X 2) (X 3) (X 0 + X 2) (X 4) := by
  funext i
  simp only [Function.comp_apply, slot, slots]
  split <;> first | rfl | split <;> first | rfl | contradiction

private theorem mono_code {x u v a s : ℕ} (h : x+u+v+a+2*s ≤ 15) :
    Cert.mono y (code x u v a s) =
    X 0 ^ x * X 1 ^ u * X 2 ^ v * X 3 ^ a * X 4 ^ s := by
  obtain ⟨hm,hx,hu,hv,ha,hs⟩ := code_digits h
  rw [RowLift.mono_eq_prod_lt y hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hx, hu, hv, ha, hs]
  rfl

private def remainder : (Fin 8 → ℚ) →ₗ[ℚ] Cut where
  toFun c := rest c (X 0) (X 1) (X 2) (X 3) (X 4)
  map_add' c d := by simp only [rest, Pi.add_apply, map_add, add_mul]; ring
  map_smul' q c := by
    simp only [rest, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
    ring

private def target : Submodule ℚ Cut :=
  (Ideal.span (Set.range cutJet)).restrictScalars ℚ ⊔ LinearMap.range remainder

private theorem rest_mem (m : ℕ) (hm : m ∈ remaining) : Cert.mono y m ∈ target := by
  apply (show LinearMap.range remainder ≤ target from le_sup_right)
  simp only [remaining, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · use fun j => if j = 0 then 1 else 0
    rw [mono_code (by decide)]
    simp [remainder, rest]
  · use fun j => if j = 1 then 1 else 0
    rw [mono_code (by decide)]
    simp [remainder, rest]
  · use fun j => if j = 2 then 1 else 0
    rw [mono_code (by decide)]
    simp [remainder, rest]
  · use fun j => if j = 3 then 1 else 0
    rw [mono_code (by decide)]
    simp [remainder, rest]
  · use fun j => if j = 4 then 1 else 0
    rw [mono_code (by decide)]
    simp [remainder, rest]
  · use fun j => if j = 5 then 1 else 0
    rw [mono_code (by decide)]
    simp [remainder, rest]
  · use fun j => if j = 6 then 1 else 0
    rw [mono_code (by decide)]
    simp [remainder, rest]
  · use fun j => if j = 7 then 1 else 0
    rw [mono_code (by decide)]
    simp [remainder, rest]

private theorem jet_mem (n : ℕ) (hn : n < 10) (ht : (sectionJet n).ok = true) (m : ℕ) :
    Cert.mono y m * Cert.eval y (sectionJet n).terms ∈ target := by
  have he : Cert.eval y (sectionJet n).terms = cutJet ⟨n,hn⟩ := by
    have h := sectionJet_gives y rfl n ht
    rw [chart] at h
    exact h
  rw [he]
  apply (show (Ideal.span (Set.range cutJet)).restrictScalars ℚ ≤ target from le_sup_left)
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))

private theorem monomial_mem (hc : CutTest.check = true)
    (d : Fin 5 →₀ ℕ) (hd : Finsupp.weight weight d = 15) :
    monomial d (1 : ℚ) ∈ target := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hd
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hd
  have h : d 0 + d 1 + d 2 + d 3 + 2 * d 4 = 15 := by
    change d 0 • (1:ℕ) + (d 1 • (1:ℕ) + (d 2 • (1:ℕ) +
      (d 3 • (1:ℕ) + d 4 • (2:ℕ)))) = 15 at hd
    simp only [smul_eq_mul, mul_one] at hd
    omega
  have hh := spans y target rest_mem jet_mem hc (code_good le_rfl h)
  rw [mono_code h.le] at hh
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one, ← mul_assoc]
  exact hh


/-- In weight 15 the ten restricted jets and the eight displayed monomials span. Equivalently,
once their independence on the section is proved, the jet multiples have rank at least 2152
over ℚ. A nonzero minor after reduction modulo one prime suffices. -/
theorem cut_span (d : Fin 5 →₀ ℕ) (hd : Finsupp.weight weight d = 15) :
    ∃ c : Fin 8 → ℚ, monomial d (1 : ℚ) - rest c (X 0) (X 1) (X 2) (X 3) (X 4) ∈
      Ideal.span (Set.range cutJet) := by
  obtain ⟨f, hf, _, ⟨c, rfl⟩, he⟩ := Submodule.mem_sup.mp (monomial_mem CutTest.verified d hd)
  refine ⟨c, ?_⟩
  rw [← he]
  exact (show f + remainder c - remainder c ∈ Ideal.span (Set.range cutJet) by
    rw [add_sub_cancel_right]; exact hf)

end
end QS.IndependentClock.Shell.Direction
