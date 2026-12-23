module

public import QS.Defs.PhysicalRankOneRows
public import QS.Lib.RankDiskOrder
import QS.Lib.RankDiskJet
import QS.Lib.RankDiskSources
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The polynomial of the actual Taylor coefficients of a function of `(l, x, z)`.

`jetPoly f N` has the coefficient `jet (f (l, ·)) i j` at `xⁱ zʲ` for `i + j ≤ N` and no other
terms (`cf_jetPoly`). A polynomial that agrees with it through degree `m ≤ N` matches `f` to
order `m` in the sense of `BoozerDisk.Matches` (`matches_of_highOrder`). -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure MvPolynomial

noncomputable section

/-- The Taylor coefficients of `f (l, ·)` at the center through total degree `N`. -/
def jetPoly (f : ℝ × ℝ × ℝ → ℝ) (N : ℕ) : Poly :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
    if i + j ≤ N then
      monomial (Finsupp.single 0 i + Finsupp.single 1 j)
        (fun l => BoozerDisk.jet (fun z => f (l, z)) i j)
    else 0

theorem cf_jetPoly (f : ℝ × ℝ × ℝ → ℝ) (N a b : ℕ) :
    coeff (jetPoly f N) a b =
      if a + b ≤ N then (fun l => BoozerDisk.jet (fun z => f (l, z)) a b) else 0 := by
  classical
  have key : ∀ i j : ℕ, (if i + j ≤ N then
      monomial (Finsupp.single 0 i + Finsupp.single 1 j)
        (fun l => BoozerDisk.jet (fun z => f (l, z)) i j) else (0 : Poly)).coeff
        (Finsupp.single 0 a + Finsupp.single 1 b) =
      if i = a ∧ j = b ∧ i + j ≤ N then (fun l => BoozerDisk.jet (fun z => f (l, z)) i j)
        else 0 := by
    intro i j
    by_cases h1 : i + j ≤ N
    · rw [if_pos h1, coeff_monomial]
      by_cases h2 : i = a ∧ j = b
      · rw [if_pos (by rw [h2.1, h2.2]), if_pos ⟨h2.1, h2.2, h1⟩]
      · rw [if_neg, if_neg (fun h => h2 ⟨h.1, h.2.1⟩)]
        intro he
        rw [fin2_ext_iff] at he
        simp at he
        exact h2 he
    · rw [if_neg h1, if_neg (fun h => h1 h.2.2)]
      rfl
  rw [coeff, jetPoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, key]
  by_cases hab : a + b ≤ N
  · rw [if_pos hab, Finset.sum_eq_single a, Finset.sum_eq_single b, if_pos ⟨rfl, rfl, hab⟩]
    · intro j _ hj
      rw [if_neg (fun h => hj h.2.1)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => if_neg (fun h => hi h.1)
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg ?_
    rintro ⟨rfl, rfl, h⟩
    exact hab h

theorem cf_jetPoly_of_le (f : ℝ × ℝ × ℝ → ℝ) {N a b : ℕ} (h : a + b ≤ N) :
    coeff (jetPoly f N) a b = fun l => BoozerDisk.jet (fun z => f (l, z)) a b := by
  rw [cf_jetPoly, if_pos h]

theorem highOrder_of_cf {k : ℕ} {P : Poly} (h : ∀ i j : ℕ, i + j < k → coeff P i j = 0) :
    HighOrder k P := by
  intro e he
  rw [finsupp_fin2 e] at he ⊢
  exact h _ _ (by rwa [degree_single_add_single] at he)

/-- Agreement with the jet polynomial through degree `m` is `Matches` to order `m`. -/
theorem matches_of_highOrder {a : Poly} {f : ℝ × ℝ × ℝ → ℝ} {m N : ℕ} (hmN : m ≤ N)
    (h : HighOrder (m + 1) (jetPoly f N - a)) : BoozerDisk.Matches a f m := by
  intro i j hij l
  have := cf_eq_of_highOrder h (i := i) (j := j) (by omega)
  rw [cf_jetPoly_of_le f (by omega)] at this
  exact (congrFun this l).symm

end

end QS.RankDisk
