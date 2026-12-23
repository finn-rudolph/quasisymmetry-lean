module

public import QS.Proofs.CoreVariationKit
import Mathlib.Analysis.Normed.Group.Bounded

/-! Pointwise bounds for the orders `O_j`.

`IsLinOrder.bound`: on a compact subset of `W`, an `O_j` expression in `(X, Y)` is bounded by
a constant times the jet seminorm `jetNorm j X Y = Σ_{|l| ≤ j} Σₖ |∂^l Zₖ|`. This is how the
identities `row5` through `row7` enter the jet estimates as `|O_j| ≤ C |j^j(U, V)|`. -/

public section

namespace QS.CoreVariation

open scoped ContDiff
open Set

/-- The jet seminorm through order `j`: `Σ_{n ≤ j} Σ_{l : Fin n → Fin 3} Σₖ |∂^l Zₖ(x)|`, with
`Z` the components of `X` and `Y`. -/
@[expose] noncomputable def jetNorm (j : ℕ) (X Y : E3 → E3) (x : E3) : ℝ :=
  ∑ n ∈ Finset.range (j + 1), ∑ l : Fin n → Fin 3, ∑ k : Fin 3 ⊕ Fin 3,
    |pds (List.ofFn l) (pairComp X Y k) x|

variable {W : Set E3} {X Y : E3 → E3} {j : ℕ} {f : E3 → ℝ}

theorem jetNorm_nonneg (x : E3) : 0 ≤ jetNorm j X Y x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Each derivative of order at most `j` is bounded by the jet seminorm. -/
theorem abs_pds_le_jetNorm (l : List (Fin 3)) (hl : l.length ≤ j) (k : Fin 3 ⊕ Fin 3)
    (x : E3) : |pds l (pairComp X Y k) x| ≤ jetNorm j X Y x := by
  have h1 : |pds l (pairComp X Y k) x| ≤
      ∑ k' : Fin 3 ⊕ Fin 3, |pds (List.ofFn l.get) (pairComp X Y k') x| := by
    rw [List.ofFn_get]
    exact Finset.single_le_sum (f := fun k' => |pds l (pairComp X Y k') x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have h2 : ∑ k' : Fin 3 ⊕ Fin 3, |pds (List.ofFn l.get) (pairComp X Y k') x| ≤
      ∑ l' : Fin l.length → Fin 3, ∑ k' : Fin 3 ⊕ Fin 3,
        |pds (List.ofFn l') (pairComp X Y k') x| :=
    Finset.single_le_sum
      (f := fun l' : Fin l.length → Fin 3 => ∑ k' : Fin 3 ⊕ Fin 3,
        |pds (List.ofFn l') (pairComp X Y k') x|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l.get)
  have h3 : ∑ l' : Fin l.length → Fin 3, ∑ k' : Fin 3 ⊕ Fin 3,
      |pds (List.ofFn l') (pairComp X Y k') x| ≤ jetNorm j X Y x :=
    Finset.single_le_sum
      (f := fun n => ∑ l' : Fin n → Fin 3, ∑ k' : Fin 3 ⊕ Fin 3,
        |pds (List.ofFn l') (pairComp X Y k') x|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
  exact h1.trans (h2.trans h3)

theorem evalTerms_bound {S : Set E3} (hS : IsCompact S) (hSW : S ⊆ W)
    (T : List ((E3 → ℝ) × List (Fin 3) × (Fin 3 ⊕ Fin 3)))
    (hT : ∀ t ∈ T, t.2.1.length ≤ j ∧ ContDiffOn ℝ ∞ t.1 W) :
    ∃ C : ℝ, ∀ x ∈ S, |evalTerms X Y T x| ≤ C * jetNorm j X Y x := by
  induction T with
  | nil => exact ⟨0, fun x _ => by simp [evalTerms_nil]⟩
  | cons t T ih =>
    obtain ⟨C, hC⟩ := ih fun s hs => hT s (List.mem_cons_of_mem _ hs)
    have ht := hT t (List.mem_cons_self ..)
    obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (ht.2.continuousOn.mono hSW)
    refine ⟨max M 0 + C, fun x hx => ?_⟩
    have hMx : |t.1 x| ≤ max M 0 := by
      have := hM x hx
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    have hp := abs_pds_le_jetNorm (X := X) (Y := Y) t.2.1 ht.1 t.2.2 x
    rw [evalTerms_cons]
    calc |t.1 x * pds t.2.1 (pairComp X Y t.2.2) x + evalTerms X Y T x|
        ≤ |t.1 x| * |pds t.2.1 (pairComp X Y t.2.2) x| + |evalTerms X Y T x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ max M 0 * jetNorm j X Y x + C * jetNorm j X Y x :=
          add_le_add (mul_le_mul hMx hp (abs_nonneg _) (le_max_right _ _)) (hC x hx)
      _ = (max M 0 + C) * jetNorm j X Y x := by ring

/-- On a compact subset of `W`, an `O_j` is bounded by a constant times the `j`-jet of
`(X, Y)`. -/
theorem IsLinOrder.bound (h : IsLinOrder W j X Y f) {S : Set E3} (hS : IsCompact S)
    (hSW : S ⊆ W) : ∃ C : ℝ, ∀ x ∈ S, |f x| ≤ C * jetNorm j X Y x := by
  obtain ⟨T, hT, he⟩ := h
  obtain ⟨C, hC⟩ := evalTerms_bound hS hSW T hT
  exact ⟨C, fun x hx => by rw [he x (hSW hx)]; exact hC x hx⟩

end QS.CoreVariation
