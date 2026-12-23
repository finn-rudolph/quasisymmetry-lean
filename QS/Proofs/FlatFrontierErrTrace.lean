module

public import QS.Proofs.FlatFrontierLocalError
import QS.Proofs.FlatFrontierEstimatesInterpolate

/-! Pass from local estimates to the assertions about complete sets
of modes and components. -/

public section

namespace QS.FrontierRows.Err

open Set Filter Topology FlatCollar FrontierStrip FrontierSeq
open scoped ContDiff

variable {d : FlatCollar} {ε : ℝ} {k : ℤ × ℤ}

theorem finite {ι : Type} [Fintype ι] {g : ι → Family} (hv : d.Valid)
    (h : ∀ i, Err d (slopes d ε k) 2 (g i)) :
    d.ModeBoundOn 2 {p | ∃ J r, d.IsSlopeComponent ε k J r ∧ ∃ i, p = (J,g i r)} := by
  constructor
  · have hs := Filter.eventually_all.mpr fun i => (h i).smooth
    obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hs
    let a := min b d.ε
    have ha := lt_min hb hv.width
    refine ⟨a,⟨ha,min_le_right _ _⟩,?_⟩
    rintro _ ⟨J,r,hJ,i,rfl⟩ n hn y hy
    exact hb' (show a ∈ Ioc 0 b from ⟨ha,min_le_left _ _⟩) i r n hn y ⟨J,hJ,hy.1⟩ hy.2
  intro a j γ h0 h1 _
  choose C hC hu using fun i => (h i).bound a j γ ⟨h0,h1⟩
  have hs := Filter.eventually_all.mpr hu
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hs
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 D,by positivity,min b d.ε,⟨lt_min hb hv.width,min_le_right _ _⟩,?_⟩
  rintro τ hτ _ ⟨J,r,hJ,i,rfl⟩ n hn y hy l hl
  have hr := Real.rpow_nonneg (d.F_nonneg_of_valid hv τ
    ⟨hτ.1,hτ.2.trans (min_le_right _ _)⟩) (2-γ)
  have he := hb' (show τ ∈ Ioc 0 b from ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩)
    i r n hn y ⟨J,hJ,hy.1⟩ hy.2 l hl
  exact he.trans (mul_le_mul_of_nonneg_right ((hD (mem_range_self i)).trans (le_max_right _ _)) hr)

theorem jet {f : Modes} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (h : Err d (tailZone N) a (fun _ => f)) (q : Sample d) (m : ℕ → ℝ) :
    q.scale.Jet q.x a (fun i z => f (q.n i) (z,m i)) := by
  have ht : Tendsto q.τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨q.small,Eventually.of_forall fun i => (q.slab i).1⟩
  have he := q.large.eventually (eventually_ge_atTop (N:ℝ))
  have hs := ht.eventually h.smooth
  refine ⟨?_,fun j => Scale.ord_of_gamma (zero_lt_one.trans ha) ?_⟩
  · filter_upwards [hs,he] with i hi hn
    exact smooth_level (hi 0 _ (q.ne i) (q.x i,m i) hn (q.lev i))
  intro γ h0 h1 _
  obtain ⟨C,-,hh⟩ := h.bound 0 j γ ⟨h0,h1⟩
  refine ⟨j.factorial*C,?_⟩
  filter_upwards [hs,he,ht.eventually hh] with i hi hn hb
  have hu := hb 0 _ (q.ne i) (q.x i,m i) hn (q.lev i)
  simp only [pow_zero,one_mul] at hu
  rw [mul_assoc]
  exact transverse_bound (hi 0 _ (q.ne i) (q.x i,m i) hn (q.lev i)) hu

end QS.FrontierRows.Err
