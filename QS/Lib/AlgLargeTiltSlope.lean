module

public import QS.Lib.AlgLargeTiltLog
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! The maximum ratio of logarithmic degree to weight is attained.
Above the last tangent weight a first counterexample would itself be
a tangent eigenvector, by the product rule for logarithmic jets. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Fixed.Image

open PowerSeries Module

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] {p : Fixed A}
  [Field K] [Algebra ℂ K] [CharZero K]
  (g : Image p K) (h : p.IntegralRates)

def Below (n : ℕ) (r : ℚ) : Prop :=
  ∀ k : ℕ, r*n < k → ∀ x, g.logSlot n k x = 0

include h in
theorem below_zero (r : ℚ) : g.Below 0 r := by
  intro k hk x
  cases k with
  | zero => simp at hk
  | succ k => rw [g.logSlot_eq,g.zero_weight h]

include h in
theorem logs_square (n k : ℕ) (r : ℚ) (hk : r*n < k)
    (ih : ∀ i < n, g.Below i r) :
    ∀ x ∈ p.m^2, g.logSlot n k x = 0 := by
  intro x hx
  rw [sq] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    have zero {z : A} (hz : z ∈ p.m) : g.logs 0 z = 0 := by
      apply PowerSeries.ext
      intro i
      rw [map_zero]
      cases i with
      | zero => rw [g.logs_zero]; exact g.constant h hz
      | succ i => exact g.zero_weight h z i
    rw [g.logSlot_eq,g.logs_mul h,map_sum]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : ij.1 = 0
    · rw [hi,zero ha,zero_mul,map_zero]
    by_cases hj : ij.2 = 0
    · rw [hj,zero hb,mul_zero,map_zero]
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    have f := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    rw [← g.logSlot_eq,← g.logSlot_eq]
    by_cases hu : r*ij.1 < uv.1
    · rw [ih _ (by omega) _ hu,zero_mul]
    have hv : r*ij.2 < uv.2 := by
      rw [← e,← f,Nat.cast_add,Nat.cast_add,mul_add] at hk
      linarith
    rw [ih _ (by omega) _ hv,mul_zero]
  · intro a b ha hb
    rw [map_add,ha,hb,add_zero]

theorem tangent {n k : ℕ} (above : ∀ x, g.logSlot n (k+1) x = 0)
    (square : ∀ x ∈ p.m^2, g.logSlot n k x = 0)
    {x : A} (ne : g.logSlot n k x ≠ 0) : Nonempty (p.Vector n) := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero ℂ ne
  let L := f.comp (g.logSlot n k)
  refine ⟨⟨L,fun he => hf (show L x = 0 by rw [he,LinearMap.zero_apply]),?_,?_⟩⟩
  · intro a
    have z : g.logSlot n k (lower p.D n a) = 0 := by
      rw [g.logSlot_eq,← g.logs_lower,coeff_derivative,← g.logSlot_eq,above,zero_mul]
    have he : L (lower p.D n a) = 0 := by rw [show L _ = _ from LinearMap.comp_apply ..,z,map_zero]
    rwa [lower_apply,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
  intro y hy
  change f (g.logSlot n k y) = 0
  rw [square _ hy,map_zero]

include h in
theorem extend_below {N : ℕ} (bound : ∀ n : ℕ, N < n → p.Vector n → False)
    (r : ℚ) (hr : ∀ n ≤ N, g.Below n r) : ∀ n, g.Below n r := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ N
    · exact hr n hn
    intro k hk x
    by_contra he
    obtain ⟨b,hb⟩ := g.logs_finite h n
    let s := (Finset.range b).filter (fun j => ∃ a, g.logSlot n j a ≠ 0)
    have mem (j : ℕ) (hj : ∃ a, g.logSlot n j a ≠ 0) : j ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hj⟩
      obtain ⟨a,ha⟩ := hj
      exact lt_of_not_ge (fun e => ha (hb j e a))
    have hm := mem k ⟨x,he⟩
    obtain ⟨i,hi,hle⟩ := s.exists_max_image id ⟨k,hm⟩
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hi).2
    have gt : r*n < i := hk.trans_le (Nat.cast_le.mpr (hle _ hm))
    have hz (y) : g.logSlot n (i+1) y = 0 := by
      by_contra hy
      exact Nat.not_succ_le_self i (hle _ (mem _ ⟨y,hy⟩))
    obtain ⟨v⟩ := g.tangent hz (g.logs_square h _ _ r gt ih) ha
    exact bound n (lt_of_not_ge hn) v

structure Slope (r : ℚ) : Prop where
  all : ∀ n, g.Below n r
  attains : ∃ n k : ℕ, 0 < n ∧ r*n = k ∧ ∃ x, g.logSlot n k x ≠ 0

include h in
theorem slope {N : ℕ} (bound : ∀ n : ℕ, N < n → p.Vector n → False)
    {i : ℕ} (hi : 0 < i) {y : A} (hy : g.term i y ≠ 0) : ∃ r : ℚ, g.Slope r := by
  classical
  choose b hb using g.logs_finite h
  let m := max N i
  let pairs := (Finset.range (m+1)).biUnion fun n => (Finset.range (b n)).image fun k => (n,k)
  let s := pairs.filter (fun t => 0 < t.1 ∧ ∃ x, g.logSlot t.1 t.2 x ≠ 0)
  have mem (n k : ℕ) (hn : 0 < n) (hm : n ≤ m) (x : A) (hx : g.logSlot n k x ≠ 0) :
      (n,k) ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr ?_,rfl⟩⟩,hn,x,hx⟩
    exact lt_of_not_ge (fun e => hx (hb _ _ e x))
  have start := mem i 0 hi (le_max_right ..) y (by rwa [g.logSlot_eq,g.logs_zero])
  let ratio (t : ℕ × ℕ) : ℚ := t.2 / (t.1 : ℚ)
  obtain ⟨⟨n,k⟩,ht,hmax⟩ := s.exists_max_image ratio ⟨(i,0),start⟩
  obtain ⟨hn,x,hx⟩ := (Finset.mem_filter.mp ht).2
  have hn' : 0 < (n : ℚ) := Nat.cast_pos.mpr hn
  refine ⟨ratio (n,k),g.extend_below h bound _ ?_,n,k,hn,div_mul_cancel₀ _ hn'.ne',x,hx⟩
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl|hp
  · exact g.below_zero h _
  intro l hl z
  by_contra hz
  have hle : (l:ℚ)/j ≤ ratio (n,k) := hmax _ (mem j l hp (hj.trans (le_max_left ..)) z hz)
  exact (not_le_of_gt hl) ((div_le_iff₀ (Nat.cast_pos.mpr hp)).mp hle)

end
end QS.ParticularAlg.Fast.Branch.Fixed.Image
