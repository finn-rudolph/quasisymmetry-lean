module

public import QS.Lib.ActiveClockFieldState
public import QS.Lib.ActiveClockFieldJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The differential rates of the Taylor data, including the zero-norm alternative. -/

@[expose] public section

namespace QS.ActiveClock

open Pressure TaylorField LaurentSeries IntermediateField

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}

theorem D_k (hr : d.RegularOn J) (hs : s ∈ J) :
    derivative ℂ (taylorAt d.k s) =
      taylorAt d.k s * (taylorAt d.pD s - taylorAt d.x s) := by
  rw [pD_eq hr hs, add_sub_cancel_right, mul_div_cancel₀ _ (taylor_ne_zero (hr.positive _ hs).ne')]

theorem D_x (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r) :
    derivative ℂ (taylorAt d.x s) =
      taylorAt d.x s ^ 2 + HahnSeries.C (d.profiles.n : ℂ) ^ 2 *
        (1 - (taylorAt d.k s ^ 4)⁻¹) +
        2 * HahnSeries.C (d.profiles.n : ℂ) * taylorAt d.Yc s / taylorAt d.k s ^ 2 := by
  have hk := taylor_ne_zero (hr.positive s hs).ne'
  have e := riccati hr hs h
  rw [x_eq, Yc_eq hr hs, derivative_mul, map_neg, derivative_C, neg_zero, zero_mul, zero_add]
  field_simp at e ⊢
  linear_combination -HahnSeries.C (d.profiles.n : ℂ) * e

/-- The rate equations on the nonzero norm locus. The two rates alone
suffice here, irrespective of the algebraicity of the angular acceleration. -/
noncomputable def radial (p Y : ℂ⸨X⸩) : ℂ⸨X⸩ :=
  derivative ℂ (p ^ 2 + Y ^ 2) / (2 * (p ^ 2 + Y ^ 2))

noncomputable def angular (p Y : ℂ⸨X⸩) : ℂ⸨X⸩ :=
  (p * derivative ℂ Y - Y * derivative ℂ p) / (p ^ 2 + Y ^ 2)

theorem rate_eq {p Y : ℂ⸨X⸩} (h : p ^ 2 + Y ^ 2 ≠ 0) :
    derivative ℂ p = radial p Y * p - angular p Y * Y ∧
    derivative ℂ Y = radial p Y * Y + angular p Y * p := by
  have h2 := two_ne
  have hG : derivative ℂ (p ^ 2 + Y ^ 2) =
      2 * (p * derivative ℂ p + Y * derivative ℂ Y) := by
    rw [map_add, sq, sq, derivative_mul, derivative_mul]
    ring
  unfold radial angular
  rw [hG, mul_div_mul_left _ _ h2]
  constructor <;> field_simp <;> ring

/-- The four initial coordinates from the rate lemma. -/
noncomputable def coordinates (d : PressureData) (s : ℝ) : Set ℂ⸨X⸩ :=
  {taylorAt d.k s, taylorAt d.x s, taylorAt d.pD s, taylorAt d.Yc s}

theorem coordinates_card (d : PressureData) (s : ℝ) : (coordinates d s).encard ≤ 4 := by
  unfold coordinates
  calc
    _ ≤ _ := Set.encard_insert_le _ _
    _ ≤ _ := add_le_add_left (Set.encard_insert_le _ _) _
    _ ≤ _ := add_le_add_left (add_le_add_left (Set.encard_insert_le _ _) _) _
    _ = _ := by rw [Set.encard_singleton]; norm_num

/-- The projection to two rates that is needed from the three P4 rows.
The nonzero test is in the field. -/
def RatesOver (d : PressureData) (s : ℝ) (A : IntermediateField ℂ ℂ⸨X⸩) : Prop :=
  taylorAt d.Gc s ≠ 0 →
    IsAlgebraic A (radial (taylorAt d.pD s) (taylorAt d.Yc s)) ∧
    IsAlgebraic A (angular (taylorAt d.pD s) (taylorAt d.Yc s))

theorem D_coordinates (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    {A : IntermediateField ℂ ℂ⸨X⸩} (ha : coordinates d s ⊆ A)
    (hR : RatesOver d s A) :
    ∀ y ∈ coordinates d s, derivative ℂ y ∈ algebraicClosure A ℂ⸨X⸩ := by
  let E := (algebraicClosure A ℂ⸨X⸩).restrictScalars ℂ
  have hE : coordinates d s ⊆ E :=
    fun _ hy => mem_algebraicClosure_iff.mpr (algebraic_of_mem (ha hy))
  have hk : taylorAt d.k s ∈ E := hE (by simp [coordinates])
  have hx : taylorAt d.x s ∈ E := hE (by simp [coordinates])
  have hp : taylorAt d.pD s ∈ E := hE (by simp [coordinates])
  have hy : taylorAt d.Yc s ∈ E := hE (by simp [coordinates])
  rintro y (rfl | rfl | hy')
  · rw [D_k hr hs]
    exact E.mul_mem hk (E.sub_mem hp hx)
  · rw [D_x hr hs h]
    exact E.add_mem (E.add_mem (pow_mem hx _) (E.mul_mem (pow_mem (C_mem E _) _)
      (E.sub_mem E.one_mem (E.inv_mem (pow_mem hk _)))))
      (E.div_mem (E.mul_mem (E.mul_mem (ofNat_mem E 2) (C_mem E _)) hy) (pow_mem hk _))
  by_cases h0 : taylorAt d.Gc s = 0
  · obtain ⟨hp0, hy0⟩ := zero_norm hr hs h0
    rcases hy' with rfl | hy'
    · rw [hp0, map_zero]; exact E.zero_mem
    · rw [Set.mem_singleton_iff.mp hy', hy0, map_zero]; exact E.zero_mem
  obtain ⟨hA, hW⟩ := hR h0
  rw [Gc_eq hr hs] at h0
  obtain ⟨dp, dy⟩ := rate_eq h0
  have ma := mem_algebraicClosure_iff.mpr hA
  have mw := mem_algebraicClosure_iff.mpr hW
  rcases hy' with rfl | hy'
  · rw [dp]
    exact E.sub_mem (E.mul_mem ma hp) (E.mul_mem mw hy)
  · rw [Set.mem_singleton_iff.mp hy', dy]
    exact E.add_mem (E.mul_mem ma hy) (E.mul_mem mw hp)

/-- It suffices that the derivatives of the generators are algebraic over
the initial field. There is no need to close a separate system for their jets. -/
theorem D_algebraic_adjoin {F K : Type*} [Field F] [Field K] [Algebra F K] [CharZero F]
    {D : K → K} (hD : IsDerivative D) (hc : ∀ c : F, D (algebraMap F K c) = 0)
    {S : Set K} (hs : ∀ y ∈ S, D y ∈ algebraicClosure (adjoin F S) K) :
    ∀ y ∈ algebraicClosure (adjoin F S) K, D y ∈ algebraicClosure (adjoin F S) K := by
  let A := adjoin F S
  let E := (algebraicClosure A K).restrictScalars F
  have hle : A ≤ E := fun y hy => mem_algebraicClosure_iff.mpr (algebraic_of_mem (E := A) hy)
  have ha : ∀ y ∈ A, D y ∈ E :=
    hD.adjoin_mem (S := S) (E := E) hle (fun c => by rw [hc]; exact E.zero_mem) hs
  exact fun _ hy => hD.algebraic_mem (A := A) (E := E) hle ha hy (mem_algebraicClosure_iff.mp hy)

theorem D_const (c : ℂ) : derivative ℂ (algebraMap ℂ ℂ⸨X⸩ c) = 0 := by
  rw [algebraMap_C, derivative_C]

theorem clock_truncate (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (hu : IsAlgebraic (d.curvatureField s) (d.clockAt s))
    {S : Set ℂ⸨X⸩} (hs₁ : coordinates d s ⊆ S)
    (hs₂ : S ⊆ insert (d.clockAt s) (coordinates d s))
    (hR : RatesOver d s (adjoin ℂ S)) {b : ℕ} (hc : S.encard ≤ ↑(b + 1 : ℕ)) :
    IsAlgebraic (d.curvatureJetField s b) (d.clockAt s) := by
  let A := adjoin ℂ S
  have hA : coordinates d s ⊆ A := hs₁.trans (subset_adjoin ℂ _)
  have hgen : ∀ y ∈ S, derivative ℂ y ∈ algebraicClosure A ℂ⸨X⸩ := by
    intro y hy
    rcases hs₂ hy with rfl | hy'
    · rw [clock_D]
      exact mem_algebraicClosure_iff.mpr (algebraic_of_mem
        (A.mul_mem (C_mem A _) (subset_adjoin ℂ _ hy)))
    exact D_coordinates hr hs h hA hR _ hy'
  have hd := D_algebraic_adjoin laurentD D_const hgen
  have hk : taylorAt d.k s ∈ algebraicClosure A ℂ⸨X⸩ :=
    mem_algebraicClosure_iff.mpr (algebraic_of_mem (hA (by simp [coordinates])))
  apply truncate_jets laurentD D_const (series_succ d.k s) hu hc
  exact fun i _ => mem_algebraicClosure_iff.mp
    (series_mem (E := (algebraicClosure A ℂ⸨X⸩).restrictScalars ℂ) hd hk i)

theorem clock_three (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (hu : IsAlgebraic (d.curvatureField s) (d.clockAt s))
    (hR : RatesOver d s (adjoin ℂ (coordinates d s))) :
    IsAlgebraic (d.curvatureJetField s 3) (d.clockAt s) :=
  clock_truncate hr hs h hu (Set.Subset.rfl) (Set.subset_insert _ _) hR
    (by norm_num; exact coordinates_card d s)

theorem clock_four (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (hu : IsAlgebraic (d.curvatureField s) (d.clockAt s))
    (hR : RatesOver d s (adjoin ℂ (insert (d.clockAt s) (coordinates d s)))) :
    IsAlgebraic (d.curvatureJetField s 4) (d.clockAt s) := by
  apply clock_truncate hr hs h hu (Set.subset_insert _ _) Set.Subset.rfl hR
  exact (Set.encard_insert_le _ _).trans
    ((add_le_add_left (coordinates_card d s) 1).trans (by norm_num))

end QS.ActiveClock
