module

public import QS.Defs.FlatCollar
import QS.Proofs.FlatFrontierEstimatesSubstitution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.Compact

/-! Compact uniformity, including the boundary derivatives of periodic functions on a
closed strip. For the phase estimates the parameter lies in a fixed square containing the
normalized slopes. -/

public section

namespace QS.FrontierStrip

open Set Filter Topology FlatCollar
open scoped ContDiff

variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem jets_on {S : Set E} (hS : UniqueDiffOn ℝ S) {f g : E → F} {x : E} (hx : x ∈ S)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (he : EqOn f g S) (i : ℕ) :
    iteratedFDeriv ℝ i f x = iteratedFDeriv ℝ i g x := by
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hS (contDiffAt_infty.mp hf i) hx,
      ← iteratedFDerivWithin_eq_iteratedFDeriv hS (contDiffAt_infty.mp hg i) hx]
  exact iteratedFDerivWithin_congr he hx i

theorem shift {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → F} {p : E}
    (hs : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (hp : ∀ x ∈ S, x+p ∈ S) (he : ∀ x ∈ S, f (x+p) = f x)
    (i : ℕ) {x : E} (hx : x ∈ S) :
    iteratedFDeriv ℝ i f (x+p) = iteratedFDeriv ℝ i f x := by
  rw [← iteratedFDeriv_comp_add_right]
  exact jets_on hS hx ((hs _ (hp x hx)).comp x (contDiffAt_id.add contDiffAt_const))
    (hs _ hx) (fun _ hz => he _ hz) i

theorem compact_bound {S : Set E} (hS : IsCompact S) {f : E → F}
    (hs : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ i ≤ j, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  have hb (i : ℕ) := hS.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ i f)
    (fun x hx => ((hs x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  induction j with
  | zero =>
    obtain ⟨C,h⟩ := hb 0
    refine ⟨max C 0,le_max_right _ _,fun x hx i hi => ?_⟩
    rw [show i = 0 by omega]
    exact (h x hx).trans (le_max_left _ _)
  | succ j ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,hD⟩ := hb (j+1)
    refine ⟨max C D,hC.trans (le_max_left _ _),fun x hx i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl|hi
    · exact (hD x hx).trans (le_max_right _ _)
    · exact (h x hx i (by omega)).trans (le_max_left _ _)

theorem slice_bound {S : Set (P × E)} (hS : IsCompact S) {f : P × E → F}
    (hs : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (j : ℕ) :
    ∃ C : ℝ, ∀ p y, (p,y) ∈ S → ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun z => f (p,z)) y‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := compact_bound hS hs j
  refine ⟨(j.factorial : ℝ) * C,fun p y hy i hi => ?_⟩
  let g (z : E) := (p,z)
  have hg : ContDiffAt ℝ ∞ g y := contDiffAt_const.prodMk contDiffAt_id
  have hd : ∀ k : ℕ, 1 ≤ k → k ≤ i → ‖iteratedFDeriv ℝ k g y‖ ≤ (1 : ℝ) ^ k := by
    intro k hk _
    rw [one_pow]
    change ‖iteratedFDeriv ℝ k (fun z => (p,id z)) y‖ ≤ 1
    rw [iteratedFDeriv_prodMk (contDiffAt_const (c := p) (n := ∞))
      (contDiffAt_id (n := ∞)) (by simp), ContinuousMultilinearMap.opNorm_prod,
      iteratedFDeriv_const_of_ne (by omega : k ≠ 0), Pi.zero_apply, norm_zero]
    exact max_le zero_le_one (norm_iteratedFDeriv_id_le hk y)
  have hh := norm_iteratedFDeriv_comp_le_at' (g := f) (f := g) (hs _ hy) hg i
    (fun k hk => h _ hy k (hk.trans hi)) hd
  rw [one_pow,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hC)

theorem strip_periodic {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    {g : ℝ × ℝ × ℝ → F} (hs : ∀ y ∈ strip ε, ContDiffAt ℝ ∞ g y)
    (hm : ∀ y ∈ strip ε, g (y + (0,L,0)) = g y)
    (hp : ∀ y ∈ strip ε, g (y + (0,0,2*Real.pi)) = g y)
    (i : ℕ) {y : ℝ × ℝ × ℝ} (hy : y ∈ strip ε) :
    ∃ m ∈ Icc 0 L, ∃ φ ∈ Icc 0 (2*Real.pi),
      iteratedFDeriv ℝ i g y = iteratedFDeriv ℝ i g (y.1,m,φ) := by
  have hS : UniqueDiffOn ℝ (strip ε) := (uniqueDiffOn_Icc hε).prod uniqueDiffOn_univ
  have a : Function.Periodic (fun m => iteratedFDeriv ℝ i g (y.1,m,y.2.2)) L := by
    intro m
    have e := shift hS hs (p := (0,L,0)) (fun z hz => ⟨by simpa using hz.1,trivial⟩) hm
      i (x := (y.1,m,y.2.2)) ⟨hy.1,trivial⟩
    simpa using e
  obtain ⟨m,hm',he⟩ := a.exists_mem_Ico₀ hL y.2.1
  have b : Function.Periodic (fun φ => iteratedFDeriv ℝ i g (y.1,m,φ)) (2*Real.pi) := by
    intro φ
    have e := shift hS hs (p := (0,0,2*Real.pi)) (fun z hz => ⟨by simpa using hz.1,trivial⟩) hp
      i (x := (y.1,m,φ)) ⟨hy.1,trivial⟩
    simpa using e
  obtain ⟨φ,hφ,hf⟩ := b.exists_mem_Ico₀ Real.two_pi_pos y.2.2
  exact ⟨m,⟨hm'.1,hm'.2.le⟩,φ,⟨hφ.1,hφ.2.le⟩,he.trans hf⟩

theorem family_periodic {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    {K : Set P} (hK : IsCompact K) {f : P × (ℝ × ℝ) → F}
    (hs : ∀ p ∈ K, ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ f (p,y))
    (hm : ∀ p ∈ K, ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε → f (p,y+(0,L)) = f (p,y))
    (j : ℕ) :
    ∃ C : ℝ, ∀ p ∈ K, ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε → ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i (fun z => f (p,z)) y‖ ≤ C := by
  obtain ⟨C,h⟩ := slice_bound (f := f)
    (hK.prod ((isCompact_Icc (a := 0) (b := ε)).prod (isCompact_Icc (a := 0) (b := L))))
    (fun _ hz => hs _ hz.1 _ hz.2.1) j
  refine ⟨C, fun p hp y hy i hi => ?_⟩
  have hS : UniqueDiffOn ℝ (Icc 0 ε ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hε).prod uniqueDiffOn_univ
  have ha : Function.Periodic (fun m => iteratedFDeriv ℝ i (fun z => f (p,z)) (y.1,m)) L := by
    intro m
    have he := shift hS (p := (0,L)) (f := fun z => f (p,z))
      (fun z hz => (hs p hp z hz.1).comp z (contDiffAt_const.prodMk contDiffAt_id))
      (fun z hz => ⟨by simpa using hz.1,trivial⟩) (fun z hz => hm p hp z hz.1)
      i (x := (y.1,m)) ⟨hy,trivial⟩
    simpa using he
  obtain ⟨m,hm',he⟩ := ha.exists_mem_Ico₀ hL y.2
  exact le_trans (le_of_eq (congrArg norm he)) (h p (y.1,m) ⟨hp,hy,hm'.1,hm'.2.le⟩ i hi)

end QS.FrontierStrip
