module

public import QS.Proofs.CoreBinormalLower
public import QS.Proofs.CoreBinormalEstimate
public import QS.Defs.AxialData
import QS.Lib.Vector3
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The top jet and the final contradiction in `BinormalKernelRotation`.

Notation: `E_t = inside U Γ s t`; a bound `M` of `jetNorm 5 X Y` on `E_t` sets the
normalization (one can take the supremum). The frame near the core is `T = B/|B|`,
`N = normalField B p` (the unit vector along `c - (c·T)T`, `c = ∇H`) and
`L = binormalField B p = T × N`; on the core `N = (o - x)/r`, `L = e`.

* `topCoeff X L N = L·(∇⁵X)(N, …, N)`, denoted by `e` for `X = U` and `f` for `X = V`.
* `HasLimitingForm`: `∇⁵X = (topCoeff X) L ⊗ N^{⊗5} + o(M)` for `X = U, V`.
* `HasSmallTopCoeffs`: `e, f = o(M)`.
* `HasSmallTopJet`: `j⁵(U, V) = o(M)`.

Proved here:
* `smallTopJet_of_limitingForm`: lower jets small, the limiting form and `e, f = o(M)` give a
  small top jet.
* `eq_zero_near_core_of_smallTopJet`: a small top jet contradicts the normalization, so the
  fields vanish on the interior of some `E_t`, an open neighborhood of `Γ`. -/

public section

namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

/-- The unit normal `N`: `c - (c·T)T` normalized, `c = ∇H`, `T = B/|B|`. -/
@[expose] noncomputable def normalField (B : E3 → E3) (p : E3 → ℝ) (y : E3) : E3 :=
  ‖gradient (totalPressure B p) y -
      inner ℝ (gradient (totalPressure B p) y) (fieldTangent B y) • fieldTangent B y‖⁻¹ •
    (gradient (totalPressure B p) y -
      inner ℝ (gradient (totalPressure B p) y) (fieldTangent B y) • fieldTangent B y)

/-- The contraction `L·(∇⁵X)(N, …, N)` of the fifth derivative. -/
@[expose] noncomputable def topCoeff (X : E3 → E3) (L N : E3 → E3) (y : E3) : ℝ :=
  ∑ k : Fin 3, ∑ l : Fin 5 → Fin 3, L y k * (∏ j, N y (l j)) * pds (List.ofFn l) (comp X k) y

/-- On small sublevels, `∇⁵X = (topCoeff X) L ⊗ N^{⊗5}` up to `η M` for
both `X` and `Y`, where `M` bounds `j⁵(X, Y)` on the sublevel. -/
@[expose] def HasLimitingForm (U Γ : Set E3) (s : E3 → ℝ) (I : Set ℝ) (X Y L N : E3 → E3) :
    Prop :=
  ∀ η : ℝ, 0 < η → ∃ t₀ ∈ I, ∀ t ∈ I, t ≤ t₀ → ∀ M : ℝ,
    (∀ z ∈ inside U Γ s t, jetNorm 5 X Y z ≤ M) → ∀ y ∈ inside U Γ s t,
      ∀ l : Fin 5 → Fin 3, ∀ k : Fin 3,
        |pds (List.ofFn l) (comp X k) y - topCoeff X L N y * L y k * ∏ j, N y (l j)| ≤ η * M ∧
        |pds (List.ofFn l) (comp Y k) y - topCoeff Y L N y * L y k * ∏ j, N y (l j)| ≤ η * M

/-- `e, f = o(M)` on small sublevels. -/
@[expose] def HasSmallTopCoeffs (U Γ : Set E3) (s : E3 → ℝ) (I : Set ℝ) (X Y L N : E3 → E3) :
    Prop :=
  ∀ η : ℝ, 0 < η → ∃ t₀ ∈ I, ∀ t ∈ I, t ≤ t₀ → ∀ M : ℝ,
    (∀ z ∈ inside U Γ s t, jetNorm 5 X Y z ≤ M) → ∀ y ∈ inside U Γ s t,
      |topCoeff X L N y| ≤ η * M ∧ |topCoeff Y L N y| ≤ η * M

/-- The whole fifth jet is `o(M)` on small sublevels. -/
@[expose] def HasSmallTopJet (U Γ : Set E3) (s : E3 → ℝ) (I : Set ℝ) (X Y : E3 → E3) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ t₀ ∈ I, ∀ t ∈ I, t ≤ t₀ → ∀ M : ℝ,
    (∀ z ∈ inside U Γ s t, jetNorm 5 X Y z ≤ M) →
      ∀ y ∈ inside U Γ s t, jetNorm 5 X Y y ≤ η * M

/-- A normalized vector has norm at most one. -/
theorem norm_normalize_le (v : E3) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne ‖v‖ 0 with h | h
  · rw [h]; simp
  · rw [inv_mul_cancel₀ h]

theorem norm_binormalField_le (B : E3 → E3) (p : E3 → ℝ) (y : E3) :
    ‖binormalField B p y‖ ≤ 1 := norm_normalize_le _

theorem norm_normalField_le (B : E3 → E3) (p : E3 → ℝ) (y : E3) :
    ‖normalField B p y‖ ≤ 1 := norm_normalize_le _

theorem abs_apply_le_one {v : E3} (hv : ‖v‖ ≤ 1) (i : Fin 3) : |v i| ≤ 1 := by
  have := PiLp.norm_apply_le v i
  rw [Real.norm_eq_abs] at this
  linarith

variable {U Γ : Set E3} {s : E3 → ℝ} {I : Set ℝ}

/-- The minimum of two labels of `I` is in `I`. -/
theorem min_mem {t₁ t₂ : ℝ} (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I) : min t₁ t₂ ∈ I := by
  rcases min_choice t₁ t₂ with h | h <;> rw [h] <;> assumption

/-- **Assembly of the top jet.** Lower jets small, the limiting form and small top
coefficients give a small fifth jet. -/
theorem smallTopJet_of_limitingForm {X Y L N : E3 → E3} (hL : ∀ y, ‖L y‖ ≤ 1)
    (hN : ∀ y, ‖N y‖ ≤ 1) (hlower : HasSmallLowerJets U Γ s I X Y)
    (hform : HasLimitingForm U Γ s I X Y L N) (hcoef : HasSmallTopCoeffs U Γ s I X Y L N) :
    HasSmallTopJet U Γ s I X Y := by
  intro η hη
  obtain ⟨η₁, hη₁_def⟩ : ∃ η₁ : ℝ, η₁ = η / 2917 := ⟨_, rfl⟩
  have hη₁ : 0 < η₁ := by rw [hη₁_def]; positivity
  obtain ⟨t₁, ht₁, h1⟩ := hlower η₁ hη₁
  obtain ⟨t₂, ht₂, h2⟩ := hform η₁ hη₁
  obtain ⟨t₃, ht₃, h3⟩ := hcoef η₁ hη₁
  refine ⟨min t₁ (min t₂ t₃), min_mem ht₁ (min_mem ht₂ ht₃), ?_⟩
  intro t ht htle M hM y hy
  have hle1 : t ≤ t₁ := htle.trans (min_le_left _ _)
  have hle2 : t ≤ t₂ := htle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : t ≤ t₃ := htle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hM0 : 0 ≤ M := (jetNorm_nonneg y).trans (hM y hy)
  have hlow := h1 t ht hle1 M hM y hy
  obtain ⟨hcX, hcY⟩ := h3 t ht hle3 M hM y hy
  -- each fifth derivative is at most `2 η₁ M`
  have hprod : ∀ l : Fin 5 → Fin 3, |∏ j, N y (l j)| ≤ 1 := by
    intro l
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => abs_apply_le_one (hN y) _
  have htopterm : ∀ l : Fin 5 → Fin 3, ∀ k : Fin 3 ⊕ Fin 3,
      |pds (List.ofFn l) (pairComp X Y k) y| ≤ 2 * η₁ * M := by
    intro l k
    have hf := h2 t ht hle2 M hM y hy l
    have hbound : ∀ (Z : E3 → E3) (i : Fin 3),
        |pds (List.ofFn l) (comp Z i) y - topCoeff Z L N y * L y i * ∏ j, N y (l j)| ≤ η₁ * M →
          |topCoeff Z L N y| ≤ η₁ * M → |pds (List.ofFn l) (comp Z i) y| ≤ 2 * η₁ * M := by
      intro Z i hd hc
      have hLi := abs_apply_le_one (hL y) i
      have hm : |topCoeff Z L N y * L y i * ∏ j, N y (l j)| ≤ η₁ * M := by
        rw [abs_mul, abs_mul]
        calc |topCoeff Z L N y| * |L y i| * |∏ j, N y (l j)|
            ≤ (η₁ * M) * 1 * 1 := by
              apply mul_le_mul (mul_le_mul hc hLi (abs_nonneg _) (by positivity)) (hprod l)
                (abs_nonneg _) (by positivity)
          _ = η₁ * M := by ring
      calc |pds (List.ofFn l) (comp Z i) y|
          = |(pds (List.ofFn l) (comp Z i) y - topCoeff Z L N y * L y i * ∏ j, N y (l j)) +
              topCoeff Z L N y * L y i * ∏ j, N y (l j)| := by ring_nf
        _ ≤ η₁ * M + η₁ * M := (abs_add_le _ _).trans (add_le_add hd hm)
        _ = 2 * η₁ * M := by ring
    cases k with
    | inl i => exact hbound X i (hf i).1 hcX
    | inr i => exact hbound Y i (hf i).2 hcY
  have hsplit : jetNorm 5 X Y y = jetNorm 4 X Y y +
      ∑ l : Fin 5 → Fin 3, ∑ k : Fin 3 ⊕ Fin 3, |pds (List.ofFn l) (pairComp X Y k) y| := by
    simp only [jetNorm]
    rw [Finset.sum_range_succ]
  have htop : ∑ l : Fin 5 → Fin 3, ∑ k : Fin 3 ⊕ Fin 3, |pds (List.ofFn l) (pairComp X Y k) y| ≤
      ∑ _l : Fin 5 → Fin 3, ∑ _k : Fin 3 ⊕ Fin 3, 2 * η₁ * M :=
    Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => htopterm l k
  have hcount : ∑ _l : Fin 5 → Fin 3, ∑ _k : Fin 3 ⊕ Fin 3, 2 * η₁ * M = 1458 * (2 * η₁ * M) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fun, nsmul_eq_mul]
    push_cast
    ring
  rw [hsplit]
  rw [hcount] at htop
  have : η₁ * M + 1458 * (2 * η₁ * M) = η * M := by rw [hη₁_def]; ring
  linarith

/-- **The final contradiction.** A small top jet forces `X = 0` on an open neighborhood of
the core (the interior of a small sublevel). -/
theorem eq_zero_near_core_of_smallTopJet {W₀ : Set E3} {X Y : E3 → E3} (hW₀ : IsOpen W₀)
    (hΓW₀ : Γ ⊆ W₀) (hX : ContDiffOn ℝ ∞ X W₀) (hY : ContDiffOn ℝ ∞ Y W₀)
    (henc : ∀ t ∈ I, IsCompact (inside U Γ s t) ∧ Γ ⊆ interior (inside U Γ s t))
    (hshrink : ∀ W : Set E3, IsOpen W → Γ ⊆ W → ∃ t ∈ I, inside U Γ s t ⊆ W)
    (htop : HasSmallTopJet U Γ s I X Y) :
    ∃ V : Set E3, IsOpen V ∧ Γ ⊆ V ∧ V ⊆ W₀ ∧ ∀ y ∈ V, X y = 0 := by
  obtain ⟨t₀, ht₀, htop'⟩ := htop (1 / 2) (by norm_num)
  obtain ⟨t₂, ht₂, hsub⟩ := hshrink W₀ hW₀ hΓW₀
  have ht : min t₀ t₂ ∈ I := min_mem ht₀ ht₂
  have hinW : inside U Γ s (min t₀ t₂) ⊆ W₀ := (inside_mono (min_le_right _ _)).trans hsub
  obtain ⟨hcpt, hint⟩ := henc _ ht
  refine ⟨interior (inside U Γ s (min t₀ t₂)), isOpen_interior, hint,
    interior_subset.trans hinW, fun y hy => ?_⟩
  have hy' : y ∈ inside U Γ s (min t₀ t₂) := interior_subset hy
  have hcont : ContinuousOn (jetNorm 5 X Y) W₀ := by
    have e : jetNorm 5 X Y = fun z => ∑ n ∈ Finset.range 6, ∑ l : Fin n → Fin 3,
        ∑ k : Fin 3 ⊕ Fin 3, |pds (List.ofFn l) (pairComp X Y k) z| := rfl
    rw [e]
    refine continuousOn_finsetSum _ fun n _ => continuousOn_finsetSum _ fun l _ =>
      continuousOn_finsetSum _ fun k _ => ?_
    exact ((contDiffOn_pds hW₀ (contDiffOn_pairComp hX hY k) _).continuousOn).abs
  obtain ⟨y₀, hy₀, hmax⟩ := hcpt.exists_isMaxOn ⟨y, hy'⟩ (hcont.mono hinW)
  have hb : ∀ z ∈ inside U Γ s (min t₀ t₂), jetNorm 5 X Y z ≤ jetNorm 5 X Y y₀ :=
    fun z hz => hmax hz
  have hM := htop' _ ht (min_le_left _ _) _ hb y₀ hy₀
  have h0 : jetNorm 5 X Y y = 0 :=
    le_antisymm ((hb y hy').trans (by linarith)) (jetNorm_nonneg y)
  ext k
  have hk := abs_pds_le_jetNorm (X := X) (Y := Y) (j := 5) [] (by simp) (Sum.inl k) y
  rw [h0] at hk
  have : |X y k| ≤ 0 := hk
  simpa using abs_nonpos_iff.mp this

end QS.CoreBinormal
