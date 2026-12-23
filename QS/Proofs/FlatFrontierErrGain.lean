module

public import QS.Proofs.FlatFrontierWeights
import QS.Proofs.FlatFrontierEstimates
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Interpolate the weighted modes as signals independent of the third coordinate, recovering
every mixed derivative with some gain over order one. -/

public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierStrip FrontierSeq
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid)
    (hF : ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Ioc 0 d.ε, d.F τ ≤ C * τ ^ M)
    {f : Modes} (h : d.ModeBound 1 {f}) (hg : Gain d f)

theorem weighed_smooth {n : ℤ} {y : Plane} (hs : ContDiffAt ℝ ∞ (f n) y) (a : ℕ) :
    ContDiffAt ℝ ∞ (weighed f a n) y :=
  (contDiffAt_const (c := (n:ℂ)^a)).mul hs

include hv hF h hg

theorem extended :
    ∃ k : ℝ, 1 < k ∧ ∃ N : ℕ, ∀ a : ℕ,
      d.Bound k {g | ∃ n : ℤ, n ≠ 0 ∧ (N:ℝ) ≤ |(n:ℝ)| ∧ g = weighed f a n ∘ project} := by
  obtain ⟨k,hk,N,hw⟩ := weighed_improves hv hF h hg
  obtain ⟨u,hu,hu'⟩ := h.1
  obtain ⟨s,hs,hF'⟩ := d.F_small hv 1 one_pos
  refine ⟨k,hk,N,fun a => ?_⟩
  apply d.bound_of_family hv _ hu.1 hu.2
  · rintro _ ⟨n,hn,_,rfl⟩ y hy
    exact (weighed_smooth (hu' _ rfl n hn (project y) hy.1) a).comp y
      project.contDiff.contDiffAt
  · intro j
    obtain ⟨C,hC,v,hv',hb⟩ := h.2 a j (1/2) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨j.factorial * C,min u (min s v),lt_min hu.1 (lt_min hs.1 hv'.1),?_⟩
    rintro τ ⟨hτ,hτ'⟩ _ ⟨n,hn,_,rfl⟩ y hy
    simp only [le_min_iff] at hτ'
    have hm := hu' _ rfl n hn (project y) ⟨hy.1.1,hy.1.2.trans hτ'.1⟩
    refine restrict_norm project_le (weighed_smooth hm a) ?_
    intro i hi
    rw [norm_weighed hm]
    exact (hb τ ⟨hτ,hτ'.2.2⟩ _ rfl n hn (project y) hy.1 i hi).trans
      (mul_le_of_le_one_right hC.le (Real.rpow_le_one
        (d.F_nonneg_of_valid hv _ ⟨hτ,hτ'.1.trans hu.2⟩)
        (hF' τ ⟨hτ,hτ'.2.1⟩) (by norm_num)))
  · intro b h0 h1
    obtain ⟨C,v,hv',hb⟩ := hw a b h0 h1
    refine ⟨C,v,hv',?_⟩
    rintro τ hτ _ ⟨n,hn,hN,rfl⟩ y hy
    exact hb _ hτ _ hn hN (project y) hy.1

theorem err_gain :
    ∃ N a, 1 < a ∧ Err d (tailZone N) a (fun _ => f) := by
  obtain ⟨k,hk,N,hb⟩ := extended hv hF h hg
  obtain ⟨u,hu,hu'⟩ := h.1
  refine ⟨N,k,hk,(Err.of_mode h le_rfl).smooth,?_⟩
  intro a j γ hγ
  obtain ⟨C,hC,s,hs,hb'⟩ := (hb a).2 j γ hγ.1 hγ.2 (hγ.2.trans hk)
  refine ⟨j.factorial * C,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hs.1,Ioc_mem_nhdsGT hu.1] with τ ht ht' r n hn y hy hx i hi
  have hm := hu' _ rfl n hn y ⟨hx.1,hx.2.trans ht'.2⟩
  have hv' : ContDiffAt ℝ ∞ (weighed f a n ∘ project) (embed y) :=
    (weighed_smooth hm a).comp (embed y) project.contDiff.contDiffAt
  have hg' := hb' _ ht _ ⟨n,hn,hy,rfl⟩ (embed y) ⟨hx,trivial⟩
  have hn' := (norm_nonneg _).trans (hg' 0 (Nat.zero_le _))
  rw [← norm_weighed hm,mul_assoc]
  exact (restrict_norm embed_le hv' (j := i) (fun l hl => hg' l (hl.trans hi))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hn')

end QS.FrontierRows
