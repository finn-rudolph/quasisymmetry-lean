module

public import QS.Lib.MomentFieldPuiseuxPlace
import QS.Lib.MomentFieldPowerField
import QS.Lib.MomentFieldValuationPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A uniform order increment for a finite extension of k(z). Compare
`MomentFieldPuiseuxPlace.exists_uniformizer_core` and `MomentFieldPowerPlace.exists_uniformizer`.
Here k need not be algebraically closed, and the increment need not be attained. -/

public section

namespace QS.RankMixed.MixedArc

open QS.MomentField QS.MomentField.Puiseux Polynomial Finset

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

theorem discrete_step {k F : IntermediateField ℝ K} {z : K} {ord : K → ℚ}
    (hF : IntermediateField.adjoin ℝ (insert z (k : Set K)) ≤ F)
    (hfg : ∃ S : Set K, S.Finite ∧ F = IntermediateField.adjoin ℝ S)
    (ha : ∀ y ∈ F, IsAlgebraic (IntermediateField.adjoin ℝ (insert z (k : Set K))) y)
    (ho : IsOrder ord) (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) (hz : ord z = -1)
    (hz0 : z ≠ 0) : ∃ σ : ℚ, 0 < σ ∧ ∀ y ∈ F, y ≠ 0 → 0 < ord y → σ ≤ ord y := by
  classical
  let E := IntermediateField.adjoin ℝ (insert z (k : Set K))
  have hEint : ∀ b ∈ E, b ≠ 0 → ∃ j : ℤ, ord b = j := by
    intro b hb hb0
    obtain ⟨p, q, hq, rfl⟩ := exists_rep_of_mem_adjoin_insert hb
    have hp : p ≠ 0 := by
      rintro rfl
      exact hb0 (by rw [map_zero, zero_div])
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hq (map_zero _)
    have hk' : ∀ c : k, c ≠ 0 → ord (algebraMap k K c) = 0 := fun c hc =>
      hk c c.2 (fun h' => hc (Subtype.ext h'))
    obtain ⟨hp1, hp2⟩ := ho.ord_aeval hk' hz0 hz hp
    obtain ⟨hq1, hq2⟩ := ho.ord_aeval hk' hz0 hz hq0
    refine ⟨(q.natDegree : ℤ) - p.natDegree, ?_⟩
    rw [ho.div hp1 hq1, hp2, hq2]
    push_cast
    ring
  obtain ⟨n, hn⟩ := exists_minpoly_natDegree_le hF hfg ha
  have hkey : ∀ y ∈ F, y ≠ 0 → ∃ k : ℤ, (n.factorial : ℚ) * ord y = k := by
    intro y hy hy0
    have hint := (ha y hy).isIntegral
    set p := minpoly E y
    have hp0 : p ≠ 0 := minpoly.ne_zero hint
    have hsum : ∑ i ∈ range (p.natDegree + 1), (p.coeff i : K) * y ^ i = 0 := by
      have := minpoly.aeval E y
      rw [aeval_eq_sum_range] at this
      simpa [Algebra.smul_def] using this
    have hne : ∃ i ∈ range (p.natDegree + 1), (p.coeff i : K) * y ^ i ≠ 0 := by
      refine ⟨p.natDegree, Finset.self_mem_range_succ _, mul_ne_zero ?_ (pow_ne_zero _ hy0)⟩
      have : p.coeff p.natDegree ≠ 0 := by
        rw [coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hp0
      exact fun h => this (Subtype.ext h)
    obtain ⟨i, hi, j, hj, hij, hbi, hbj, hord⟩ := QS.MomentField.Puiseux.exists_tie ho _ _ hsum hne
    have hci : (p.coeff i : K) ≠ 0 := left_ne_zero_of_mul hbi
    have hcj : (p.coeff j : K) ≠ 0 := left_ne_zero_of_mul hbj
    obtain ⟨ki, hki⟩ := hEint _ (p.coeff i).2 hci
    obtain ⟨kj, hkj⟩ := hEint _ (p.coeff j).2 hcj
    rw [ho.mul _ _ hci (pow_ne_zero _ hy0), ho.mul _ _ hcj (pow_ne_zero _ hy0), ho.pow hy0,
      ho.pow hy0, hki, hkj] at hord
    have hi' : i ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (hn y hy)
    have hj' : j ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (hn y hy)
    set d : ℤ := (i : ℤ) - j with hd
    have hd0 : d ≠ 0 := by omega
    have hdvd : d ∣ (n.factorial : ℤ) := by
      rw [← Int.natAbs_dvd]
      exact Int.natCast_dvd_natCast.mpr
        (Nat.dvd_factorial (Int.natAbs_pos.mpr hd0) (by omega))
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m * (kj - ki), ?_⟩
    have hm' : (n.factorial : ℚ) = (d : ℚ) * m := by exact_mod_cast hm
    have hdq : (d : ℚ) = (i : ℚ) - j := by rw [hd]; push_cast; ring
    rw [hm', hdq]
    push_cast
    linear_combination (m : ℚ) * hord

  have hn' : 0 < (n.factorial:ℚ) := by exact_mod_cast n.factorial_pos
  refine ⟨1/n.factorial,div_pos one_pos hn',?_⟩
  intro y hy hy0 hp
  obtain ⟨j,hj⟩ := hkey y hy hy0
  have h0 : 0 < (j:ℚ) := hj ▸ mul_pos hn' hp
  have h1 : 1 ≤ j := Int.add_one_le_of_lt (by exact_mod_cast h0 : 0 < j)
  rw [div_le_iff₀ hn',mul_comm,hj]
  exact_mod_cast h1

end QS.RankMixed.MixedArc
