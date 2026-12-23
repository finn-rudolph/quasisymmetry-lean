module

public import QS.Proofs.IndependentClockDimensionFree
public import QS.Lib.IndependentClockDimensionOffset
import Mathlib.Tactic.Ring

/-! Supply the two sets of coefficient fields for the conic calculation. -/

public section

namespace QS.IndependentClock.FreeTest

open Pressure TaylorField ActiveClock ActiveClock.Polar IntermediateField LaurentSeries

variable {d : PressureData} {J : Set ℝ} {s : ℝ} (h : FreeTest d J s)
include h

theorem ground {A : IntermediateField ℂ ℂ⸨X⸩} (hk : taylorAt d.k s ∈ A)
    (hg : taylorAt d.Gc s ∈ A) (i : ℕ) (hi : i ∈ Conic.quiet)
    (hx : i ≠ 4) (hp : i ≠ 5) (hy : i ≠ 12) : polarPoint d s i ∈ A := by
  simp only [Conic.quiet, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · exact hk
  · change jetVars d s 1 ∈ A
    rw [jet_k_inv h.regular h.center]
    exact A.inv_mem hk
  · exact jet_const _ d s 2 (by decide)
  · exact jet_const _ d s 3 (by decide)
  · exact (hx rfl).elim
  · exact (hp rfl).elim
  · exact (hy rfl).elim
  · exact jet_const _ d s 25 (by decide)
  · exact jet_const _ d s 26 (by decide)
  · exact jet_const _ d s 27 (by decide)
  · exact jet_const _ d s 28 (by decide)
  · exact jet_const _ d s 29 (by decide)
  · exact jet_const _ d s 30 (by decide)
  · exact jet_const _ d s 35 (by decide)
  · exact jet_const _ d s 36 (by decide)
  · exact jet_const _ d s 37 (by decide)
  · rw [Gc_eq h.regular h.center] at hg
    exact A.inv_mem (A.mul_mem (ofNat_mem _ 24) hg)

theorem fixed_norm (i : ℕ) (hi : i ∈ fixedState) (hx : i ≠ 4) (hp : i ≠ 5) (hy : i ≠ 12) :
    polarPoint d s i ∈ normField d s := by
  have hs : i ∈ [19,20,21,22] ++ Conic.quiet := of_decide_eq_true (List.all_eq_true.mp
    (show fixedState.all (fun n => decide (n ∈ [19,20,21,22] ++ Conic.quiet)) = true by decide)
      i hi)
  have hl := base_le_norm d s
  rcases List.mem_append.mp hs with hs | hs
  · have h₁ := h.toChart.early 1 1 (by decide) (by unfold TransportPairs.slot; decide)
    have h₂ := h.toChart.early 2 2 le_rfl (by unfold TransportPairs.slot; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hl h₁.1
    · exact hl h₁.2
    · exact hl h₂.1
    · exact hl h₂.2
  exact h.ground (hl (k_mem_base d s)) (norm_mem d s) i hs hx hp hy

theorem partials : ∀ z ∈ normField d s,
    AffineOver (normField d s) (taylorAt d.pD s - taylorAt d.x s) (derivative ℂ z) := by
  have hl := base_le_norm d s
  intro z hz
  apply AffineOver.algebraic_deriv laurentD hl _ hz (h.alg z hz)
  apply AffineOver.adjoin_deriv laurentD hl D_const
  rintro _ (rfl | ht)
  · rw [D_k h.regular h.center]
    exact (AffineOver.self _ _).mul_left (hl (k_mem_base d s))
  rw [Set.mem_singleton_iff.mp ht, pairClock_D]
  exact .const (mul_mem (C_mem _ _) (hl (clock_mem_base d s)))

theorem setup : Conic.Setup (reals (normField d s))
    (reals (fiber (normField d s) (taylorAt d.pD s) (taylorAt d.Yc s)))
    (polarPoint d s) laurentD.intDeriv := by
  have f := h.norm_conic
  refine ⟨f,h.orbit,h.tilt_trans,h.fixed_norm,?_,real_D⟩
  intro z hz
  obtain ⟨a,ha,b,hb,he⟩ := h.partials _ hz
  refine ⟨-a, neg_mem ha, _, add_mem (mul_mem (f.le ha) f.pm) (f.le hb), ?_⟩
  change derivative ℂ z = -a*taylorAt d.x s+(a*taylorAt d.pD s+b)
  rw [he]
  ring

theorem offset : taylorAt d.Gc s ∈ plane d s := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  have he := h.setup.special (fun _ hz => h.partials _ hz)
  rw [Gc_eq h.regular h.center]
  change Conic.g (polarPoint d s) ∈ plane d s
  rw [he]
  exact (plane d s).sub_mem (pow_mem (jet_const _ d s 35 (by decide)) 2)
    ((plane d s).div_mem (pow_mem (k_plane d s) 2) (ofNat_mem _ 4))

theorem plane_deriv : ∀ t ∈ plane d s, derivative ℂ t ∈
    fiber (plane d s) (taylorAt d.pD s) (taylorAt d.Yc s) := by
  let R := fiber (plane d s) (taylorAt d.pD s) (taylorAt d.Yc s)
  have hl : plane d s ≤ R := (Set.subset_insert _ _).trans
    ((Set.subset_insert _ _).trans (subset_adjoin _ _))
  have hp : taylorAt d.pD s ∈ R :=
    subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hy : taylorAt d.Yc s ∈ R := subset_adjoin ℂ _ (Set.mem_insert _ _)
  have hk := hl (k_plane d s)
  have hx := hl (x_plane d s)
  apply laurentD.adjoin_mem hl (fun c => by rw [D_const]; exact zero_mem _)
  rintro _ (rfl | hm)
  · rw [D_x h.regular h.center h.rows]
    exact R.add_mem (R.add_mem (pow_mem hx _) (R.mul_mem (pow_mem (C_mem R _) _)
      (R.sub_mem R.one_mem (R.inv_mem (pow_mem hk _)))))
      (R.div_mem (R.mul_mem (R.mul_mem (ofNat_mem _ 2) (C_mem _ _)) hy) (pow_mem hk _))
  rw [Set.mem_singleton_iff.mp hm, D_k h.regular h.center]
  exact R.mul_mem hk (R.sub_mem hp hx)

theorem special : Conic.Special (reals (plane d s))
    (reals (fiber (plane d s) (taylorAt d.pD s) (taylorAt d.Yc s)))
    (polarPoint d s) laurentD.intDeriv := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  refine ⟨h.conic (fun _ ht => algebraic_of_mem (plane_le_tilt d s ht)) h.offset,
    h.orbit,?_,h.plane_deriv,real_D,h.setup.special (fun _ hz => h.partials _ hz)⟩
  intro i hi hp hy
  by_cases hx : i = 4
  · rw [hx]; exact x_plane d s
  exact h.ground (k_plane d s) h.offset i hi hx hp hy

end QS.IndependentClock.FreeTest
