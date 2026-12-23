module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.IntervalCases

/-! Diagonal fourth jets of a function invariant along a vector field.

* `multilinear_four_quartic`: on a two-dimensional family of directions, the diagonal of a
  real 4-linear form is a binary quartic (no symmetry needed).
* `iteratedFDeriv_four_add_field` (proved): for `Ψ` with `dΨ(B) = 0` on an open set, jets of
  orders one to three vanishing at `x` and `d(D³Ψ)(x)(B x) = 0`, the diagonal fourth jet at `x`
  ignores the direction `B`. `D⁴Ψ(x)` vanishes with `B x` in slot 0 by the stationarity, in
  slot 3 by Mathlib's Leibniz *bound* for the third derivative of `dΨ(B - B x)` (every term
  has a vanishing factor), and in slots 1, 2 by the symmetries `(0 1)` and `(1 2)`, which need
  only the symmetry of second derivatives (`isSymmSndFDerivAt`).
* The transport of the diagonal fourth jet along the variational equation is in
  `ZeroMomentJetTransport`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff

/-- The diagonal of a real 4-linear form on the span of two vectors is a binary quartic. -/
theorem multilinear_four_quartic (M : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E3) ℝ)
    (e₁ e₂ : E3) :
    ∃ c₀ c₁ c₂ c₃ c₄ : ℝ, ∀ u v : ℝ,
      M (fun _ => u • e₁ + v • e₂) =
        c₄ * u ^ 4 + c₃ * u ^ 3 * v + c₂ * u ^ 2 * v ^ 2 + c₁ * u * v ^ 3 + c₀ * v ^ 4 := by
  classical
  set X : Finset (Fin 4) → ℝ := fun s => M (s.piecewise (fun _ => e₁) (fun _ => e₂)) with hX
  refine ⟨∑ s, if s.card = 0 then X s else 0, ∑ s, if s.card = 1 then X s else 0,
    ∑ s, if s.card = 2 then X s else 0, ∑ s, if s.card = 3 then X s else 0,
    ∑ s, if s.card = 4 then X s else 0, fun u v => ?_⟩
  have h1 : (fun _ : Fin 4 => u • e₁ + v • e₂) = (fun _ => u • e₁) + (fun _ => v • e₂) := rfl
  have h2 : ∀ s : Finset (Fin 4),
      M (s.piecewise (fun _ => u • e₁) (fun _ => v • e₂)) =
        u ^ s.card * v ^ (4 - s.card) * X s := by
    intro s
    have hs : s.piecewise (fun _ : Fin 4 => u • e₁) (fun _ => v • e₂) =
        fun i => (s.piecewise (fun _ => u) (fun _ => v) i) •
          s.piecewise (fun _ : Fin 4 => e₁) (fun _ => e₂) i := by
      funext i
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
    rw [hs, M.map_smul_univ, Finset.prod_piecewise, smul_eq_mul]
    simp [Finset.prod_const, Finset.card_univ_sdiff, hX]
  rw [h1, M.map_add_univ]
  simp_rw [h2]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : s.card ≤ 4 := by simpa using Finset.card_le_univ s
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 by omega) with
    h | h | h | h | h <;> simp [h] <;> ring

section Tangent

variable {Ψ : E3 → ℝ} {B : E3 → E3} {W : Set E3} {x : E3}

/-- `D⁴Ψ(x)(m) = d(d(d(dΨ)))(x) m₀ m₁ m₂ m₃`. -/
theorem iteratedFDeriv_four_eq (m : Fin 4 → E3) :
    iteratedFDeriv ℝ 4 Ψ x m =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) x (m 0) (m 1) (m 2) (m 3) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

/-- Symmetry of the fourth derivative in its first two slots. -/
theorem fderiv_four_swap01 (hΨ : ContDiffAt ℝ ∞ Ψ x) (a b c d : E3) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) x a b c d =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) x b a c d := by
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ Ψ)) x :=
    (hΨ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  rw [h2.isSymmSndFDerivAt (by simp) a b]

/-- `D³Ψ(y)(m) = d(d(dΨ))(y) m₀ m₁ m₂`. -/
theorem iteratedFDeriv_three_eq {y : E3} (m : Fin 3 → E3) :
    iteratedFDeriv ℝ 3 Ψ y m = fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) y (m 0) (m 1) (m 2) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

/-- Symmetry of the fourth derivative in its middle slots: differentiate the symmetry of the
third derivative in its first two slots, which holds near `x`. -/
theorem iteratedFDeriv_four_swap12 (hW : IsOpen W) (hΨ : ContDiffOn ℝ ∞ Ψ W) (hx : x ∈ W)
    (m : Fin 4 → E3) :
    iteratedFDeriv ℝ 4 Ψ x m = iteratedFDeriv ℝ 4 Ψ x ![m 0, m 2, m 1, m 3] := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 3 Ψ) x :=
    ((hΨ.contDiffAt (hW.mem_nhds hx)).iteratedFDeriv_right (m := 1) (i := 3)
      (by simp)).differentiableAt (by simp)
  have hev : (fun y => iteratedFDeriv ℝ 3 Ψ y (Fin.tail m)) =ᶠ[nhds x]
      (fun y => iteratedFDeriv ℝ 3 Ψ y ![m 2, m 1, m 3]) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    have hy' : ContDiffAt ℝ ∞ (fderiv ℝ Ψ) y :=
      (hΨ.contDiffAt (hW.mem_nhds hy)).fderiv_right (m := ∞) (by simp)
    rw [iteratedFDeriv_three_eq, iteratedFDeriv_three_eq]
    exact congrArg (fun T : E3 →L[ℝ] ℝ => T (m 3))
      (hy'.isSymmSndFDerivAt (by simp) (m 1) (m 2))
  rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left,
    ← fderiv_continuousMultilinear_apply_const_apply hd (Fin.tail m) (m 0)]
  have ht : Fin.tail ![m 0, m 2, m 1, m 3] = ![m 2, m 1, m 3] := rfl
  rw [ht, ← fderiv_continuousMultilinear_apply_const_apply hd ![m 2, m 1, m 3], hev.fderiv_eq]
  rfl

/-- The fourth jet vanishes with the field in the last slot, by the Leibniz bound for the third
derivative of `dΨ(B - B x) = -dΨ(B x)`: every term has a vanishing factor. -/
theorem iteratedFDeriv_four_last (hW : IsOpen W) (hΨ : ContDiffOn ℝ ∞ Ψ W)
    (hB : ContDiffOn ℝ ∞ B W) (hinv : ∀ y ∈ W, fderiv ℝ Ψ y (B y) = 0) (hx : x ∈ W)
    (hjet : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → iteratedFDeriv ℝ j Ψ x = 0) (m : Fin 4 → E3)
    (hm : m 3 = B x) : iteratedFDeriv ℝ 4 Ψ x m = 0 := by
  have hG : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) W := hΨ.fderiv_of_isOpen hW (m := ∞) (by simp)
  have hβ : ContDiffOn ℝ ∞ (fun y => B y - B x) W := hB.sub contDiffOn_const
  -- the third derivative of `y ↦ dΨ(y)(B y - B x)` vanishes at `x`
  have hbil : iteratedFDeriv ℝ 3 (fun y => fderiv ℝ Ψ y (B y - B x)) x = 0 := by
    have hb := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear
      (ContinuousLinearMap.id ℝ (E3 →L[ℝ] ℝ)) hG hβ hW.uniqueDiffOn hx (n := 3) (by simp)
    rw [iteratedFDerivWithin_of_isOpen 3 hW hx] at hb
    have hz : ∀ i, i ≤ 2 → ‖iteratedFDerivWithin ℝ i (fderiv ℝ Ψ) W x‖ = 0 := by
      intro i hi
      rw [iteratedFDerivWithin_of_isOpen i hW hx, norm_iteratedFDeriv_fderiv,
        hjet (i + 1) (by omega) (by omega), norm_zero]
    have h3 : ‖iteratedFDerivWithin ℝ 0 (fun y => B y - B x) W x‖ = 0 := by
      rw [norm_iteratedFDerivWithin_zero, sub_self, norm_zero]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hz 0 (by omega),
      hz 1 (by omega), hz 2 (by omega), h3] at hb
    simp only [mul_zero, zero_mul, add_zero, ContinuousLinearMap.id_apply] at hb
    exact norm_le_zero_iff.1 hb
  -- hence so does that of `y ↦ dΨ(y)(B x)`
  have hconst : iteratedFDeriv ℝ 3 (fun y => fderiv ℝ Ψ y (B x)) x = 0 := by
    have hev : (fun y => fderiv ℝ Ψ y (B x)) =ᶠ[nhds x]
        -(fun y => fderiv ℝ Ψ y (B y - B x)) := by
      filter_upwards [hW.mem_nhds hx] with y hy
      simp only [Pi.neg_apply, map_sub, hinv y hy, zero_sub, neg_neg]
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) 3).eq_of_nhds, iteratedFDeriv_neg, Pi.neg_apply, hbil,
      neg_zero]
  have happ := iteratedFDerivWithin_clm_apply_const_apply hW.uniqueDiffOn hG (i := 3)
    (by simp) hx (u := B x) (m := Fin.init m)
  rw [iteratedFDerivWithin_of_isOpen 3 hW hx, iteratedFDerivWithin_of_isOpen 3 hW hx,
    hconst] at happ
  rw [iteratedFDeriv_succ_apply_right]
  have hl : m (Fin.last 3) = B x := hm
  rw [hl, ← happ]
  rfl

/-- The diagonal fourth jet ignores the field direction where the jets of orders one to three
vanish, provided the third jet is stationary along the field (as on a curve of such points).
Slot 0 vanishes by stationarity, slot 3 by `iteratedFDeriv_four_last`, slots 1 and 2 by the
symmetries in the first and last pairs of slots; expand by multilinearity. -/
theorem iteratedFDeriv_four_add_field (hW : IsOpen W)
    (hΨ : ContDiffOn ℝ ∞ Ψ W) (hB : ContDiffOn ℝ ∞ B W)
    (hinv : ∀ y ∈ W, fderiv ℝ Ψ y (B y) = 0) (hx : x ∈ W)
    (hjet : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → iteratedFDeriv ℝ j Ψ x = 0)
    (htan : fderiv ℝ (iteratedFDeriv ℝ 3 Ψ) x (B x) = 0) (c : ℝ) (e : E3) :
    iteratedFDeriv ℝ 4 Ψ x (fun _ => c • B x + e) = iteratedFDeriv ℝ 4 Ψ x (fun _ => e) := by
  classical
  have hΨx : ContDiffAt ℝ ∞ Ψ x := hΨ.contDiffAt (hW.mem_nhds hx)
  have h0 : ∀ m : Fin 4 → E3, m 0 = B x → iteratedFDeriv ℝ 4 Ψ x m = 0 := by
    intro m hm
    rw [iteratedFDeriv_succ_apply_left, hm, htan]
    rfl
  have h3 := iteratedFDeriv_four_last hW hΨ hB hinv hx hjet
  have h1 : ∀ m : Fin 4 → E3, m 1 = B x → iteratedFDeriv ℝ 4 Ψ x m = 0 := by
    intro m hm
    have h := h0 ![m 1, m 0, m 2, m 3] hm
    rw [iteratedFDeriv_four_eq] at h ⊢
    rw [fderiv_four_swap01 hΨx]
    exact h
  have hslot : ∀ (i : Fin 4) (m : Fin 4 → E3), m i = B x → iteratedFDeriv ℝ 4 Ψ x m = 0 := by
    intro i m hm
    fin_cases i
    · exact h0 m hm
    · exact h1 m hm
    · rw [iteratedFDeriv_four_swap12 hW hΨ hx]
      exact h1 _ hm
    · exact h3 m hm
  have h1 : (fun _ : Fin 4 => c • B x + e) = (fun _ => c • B x) + (fun _ => e) := rfl
  rw [h1, ContinuousMultilinearMap.map_add_univ, Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hs
    have hm : s.piecewise (fun _ => c • B x) (fun _ => e) =
        Function.update (s.piecewise (fun _ => c • B x) (fun _ => e)) i (c • B x) := by
      rw [eq_comm, Function.update_eq_self_iff, Finset.piecewise_eq_of_mem _ _ _ hi]
    rw [hm, ContinuousMultilinearMap.map_update_smul, hslot i _ (by simp), smul_zero]
  · simp

end Tangent

end QS.ZeroMoment
