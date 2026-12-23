module

public import QS.Proofs.FlatFrontierSeqMode
import QS.Proofs.FlatFrontierEstimates
import QS.Proofs.FlatFrontierEstimatesInterpolate
import QS.Proofs.FlatFrontierEstimatesSubstitution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Interpolate the improved values on the entire slab, uniformly
in both the meridian and the frequency. An exponent up to two suffices. -/

@[expose] public section

namespace QS.FrontierSeq

open Set Filter Topology FlatCollar
open scoped ContDiff

def Gain (d : FlatCollar) (f : Modes) : Prop :=
  ∃ k : ℝ, 1 < k ∧ k ≤ 2 ∧ ∀ (q : Sample d) (m : ℕ → ℝ),
    q.scale.Jet q.x k (fun i z => f (q.n i) (z,m i))

noncomputable def liftMode (f : Modes) (n : ℤ) (m : ℝ) : Signal :=
  fun y => f n (y.1,m)

theorem lift_bound {x : ℝ × ℝ × ℝ} {f : Modes} {n : ℤ} {m C : ℝ} {j : ℕ}
    (hs : ContDiffAt ℝ ∞ (f n) (x.1,m))
    (h : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (f n) (x.1,m)‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (liftMode f n m) x‖ ≤ j.factorial * C := by
  let g (y : ℝ × ℝ × ℝ) := (y.1,m)
  have hg : ContDiffAt ℝ ∞ g x := contDiffAt_fst.prodMk contDiffAt_const
  have hd : ∀ k : ℕ, 1 ≤ k → k ≤ j → ‖iteratedFDeriv ℝ k g x‖ ≤ (1 : ℝ) ^ k := by
    intro k hk _
    rw [one_pow]
    unfold g
    rw [iteratedFDeriv_prodMk (contDiffAt_fst (n := ∞)) (contDiffAt_const (c := m) (n := ∞))
      (by simp), ContinuousMultilinearMap.opNorm_prod,
      iteratedFDeriv_const_of_ne (by omega : k ≠ 0), Pi.zero_apply, norm_zero]
    refine max_le ?_ zero_le_one
    let L := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
      rw [one_mul]; exact norm_fst_le _
    have hl := L.norm_iteratedFDeriv_comp_left (n := k) (contDiffAt_id (x := x) (n := ∞)) (by simp)
    exact hl.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (norm_iteratedFDeriv_id_le hk x))
  have hh := norm_iteratedFDeriv_comp_le_at' (g := f n) (f := g) hs hg j h hd
  rwa [one_pow,mul_one] at hh

theorem drop_bound {x m C : ℝ} {f : Modes} {n : ℤ} {j : ℕ}
    (hs : ContDiffAt ℝ ∞ (liftMode f n m) (x,0,0))
    (h : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (liftMode f n m) (x,0,0)‖ ≤ C) :
    ‖iteratedDeriv j (fun z => f n (z,m)) x‖ ≤ j.factorial * C := by
  let g (t : ℝ) := (t,((0,0) : ℝ × ℝ))
  have hg : ContDiffAt ℝ ∞ g x := contDiffAt_id.prodMk contDiffAt_const
  have hd : ∀ k : ℕ, 1 ≤ k → k ≤ j → ‖iteratedFDeriv ℝ k g x‖ ≤ (1 : ℝ) ^ k := by
    intro k hk _
    rw [one_pow]
    change ‖iteratedFDeriv ℝ k (fun z => (id z,((0,0) : ℝ × ℝ))) x‖ ≤ 1
    rw [iteratedFDeriv_prodMk (contDiffAt_id (n := ∞))
      (contDiffAt_const (c := ((0,0) : ℝ × ℝ)) (n := ∞)) (by simp),
      ContinuousMultilinearMap.opNorm_prod,iteratedFDeriv_const_of_ne (by omega : k ≠ 0),
      Pi.zero_apply,norm_zero]
    exact max_le (norm_iteratedFDeriv_id_le hk x) zero_le_one
  have hh := norm_iteratedFDeriv_comp_le_at' (g := liftMode f n m) (f := g) hs hg j h hd
  rw [one_pow,mul_one,norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
  exact hh

variable {d : FlatCollar} {f : Modes}

theorem gain (hv : d.Valid) (h : d.ModeBound 1 {f})
    (hg : Improves d f (fun _ _ => True)) : Gain d f := by
  obtain ⟨k,hk,N,η,hη,hg⟩ := hg
  obtain ⟨s,hs,hF⟩ := d.F_small hv 1 one_pos
  obtain ⟨u,hu,hu'⟩ := h.1
  let S : Set Signal := {g | ∃ n : ℤ, n ≠ 0 ∧ N ≤ |(n : ℝ)| ∧ ∃ m, g = liftMode f n m}
  have hb : d.Bound k S := by
    apply d.bound_of_family hv _ hu.1 hu.2
    · rintro _ ⟨n,hn,_,m,rfl⟩ y hy
      exact (hu' _ rfl n hn (y.1,m) hy.1).comp y (contDiffAt_fst.prodMk contDiffAt_const)
    · intro j
      obtain ⟨C,hC,v,hv',hb⟩ := h.2 0 j (1/2) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨j.factorial * C,min u (min s v),lt_min hu.1 (lt_min hs.1 hv'.1),?_⟩
      rintro τ ⟨hτ,hτ'⟩ _ ⟨n,hn,_,m,rfl⟩ y hy
      simp only [le_min_iff] at hτ'
      apply lift_bound (hu' _ rfl _ hn _ ⟨hy.1.1,hy.1.2.trans hτ'.1⟩)
      intro i hi
      have hh := hb τ ⟨hτ,hτ'.2.2⟩ _ rfl n hn (y.1,m) hy.1 i hi
      rw [pow_zero,one_mul] at hh
      exact hh.trans (mul_le_of_le_one_right hC.le (Real.rpow_le_one
        (d.F_nonneg_of_valid hv _ ⟨hτ,hτ'.1.trans hu.2⟩)
        (hF τ ⟨hτ,hτ'.2.1⟩) (by norm_num)))
    · intro b h0 h1
      refine ⟨1,min s η,lt_min hs.1 hη.1,?_⟩
      rintro τ ⟨hτ,hτ'⟩ _ ⟨n,hn,hn',m,rfl⟩ y hy
      rw [one_mul]
      exact (hg τ ⟨hτ,(le_min_iff.mp hτ').2⟩ _ hy.1 trivial m n hn hn').trans
        (Real.rpow_le_rpow_of_exponent_ge'
          (d.F_nonneg_of_valid hv _ ⟨hτ,((le_min_iff.mp hτ').1).trans hs.2⟩)
          (hF _ ⟨hτ,(le_min_iff.mp hτ').1⟩) h0.le h1.le)
  refine ⟨min k 2,lt_min hk (by norm_num),min_le_right _ _,fun q m => ?_⟩
  apply Scale.Jet.weaken (k := k) _ (min_le_left _ _)
  have hn := q.large.eventually (eventually_ge_atTop (N:ℝ))
  have hm : ∀ᶠ i in atTop, liftMode f (q.n i) (m i) ∈ S :=
    hn.mono fun i hi => ⟨_,q.ne i,hi,_,rfl⟩
  refine ⟨?_,fun j => Scale.ord_of_gamma (by linarith : 0 < k) ?_⟩
  · filter_upwards [q.levels hu.1] with i hi
    exact (hu' _ rfl _ (q.ne i) _ hi).comp _ (contDiffAt_id.prodMk contDiffAt_const)
  intro γ h0 h1 hγ
  obtain ⟨C,_,w,hw,hb'⟩ := hb.2 j γ h0 h1 hγ
  obtain ⟨b,hb₀,hb₁⟩ := hb.1
  refine ⟨j.factorial * C,?_⟩
  filter_upwards [hm,q.shrink hw.1,q.levels hb₀.1] with i hi ht hx
  rw [mul_assoc]
  exact drop_bound (hb₁ _ hi _ ⟨hx,trivial⟩) (hb' _ ht _ hi _ ⟨q.lev i,trivial⟩)

end QS.FrontierSeq
