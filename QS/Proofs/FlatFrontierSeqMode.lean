module

public import QS.Proofs.FlatFrontierSample
import QS.Proofs.FlatFrontierEstimatesSubstitution
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Uniform Fourier errors give a transverse error jet at any moving
meridian, including a different slope component at every index. -/

public section

namespace QS.FrontierSeq

open Set Filter Topology FlatCollar
open scoped ContDiff

theorem transverse_bound {f : ℝ × ℝ → ℂ} {x m C : ℝ} (hf : ContDiffAt ℝ ∞ f (x,m))
    {j : ℕ} (h : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f (x,m)‖ ≤ C) :
    ‖iteratedDeriv j (fun z => f (z,m)) x‖ ≤ j.factorial * C := by
  let g (t : ℝ) := (t,m)
  have hg : ContDiffAt ℝ ∞ g x := contDiffAt_id.prodMk contDiffAt_const
  have hd : ∀ k : ℕ, 1 ≤ k → k ≤ j → ‖iteratedFDeriv ℝ k g x‖ ≤ (1 : ℝ) ^ k := by
    intro k hk _
    rw [one_pow]
    change ‖iteratedFDeriv ℝ k (fun z => (id z,m)) x‖ ≤ 1
    rw [iteratedFDeriv_prodMk (contDiffAt_id (n := ∞)) (contDiffAt_const (c := m) (n := ∞))
      (by simp), ContinuousMultilinearMap.opNorm_prod,
      iteratedFDeriv_const_of_ne (by omega : k ≠ 0), Pi.zero_apply, norm_zero]
    exact max_le (norm_iteratedFDeriv_id_le hk x) zero_le_one
  have hh := norm_iteratedFDeriv_comp_le_at' (g := f) (f := g) hf hg j h hd
  rw [one_pow,mul_one,norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
  exact hh

theorem Scale.ord_of_gamma {s : Scale} {f : ℕ → ℂ} {k : ℝ} (hk : 0 < k)
    (h : ∀ γ : ℝ, 0 < γ → γ < 1 → γ < k → ∃ C : ℝ,
      ∀ᶠ i in atTop, ‖f i‖ ≤ C * s.F i ^ (k-γ)) : s.Ord k f := by
  apply Scale.ord_of_bound
  intro b hb
  let γ := min (k-b) (min 1 k / 2)
  have hγ : 0 < γ := lt_min (sub_pos.mpr hb) (half_pos (lt_min zero_lt_one hk))
  have hg : γ < min 1 k :=
    (min_le_right _ _).trans_lt (half_lt_self (lt_min zero_lt_one hk))
  obtain ⟨C,hC⟩ := h γ hγ (hg.trans_le (min_le_left _ _)) (hg.trans_le (min_le_right _ _))
  refine ⟨max C 0,?_⟩
  filter_upwards [hC,s.le_one] with i hi h1
  refine hi.trans (mul_le_mul (le_max_left _ _) ?_ (Real.rpow_nonneg (s.pos i).le _)
    (le_max_right _ _))
  apply Real.rpow_le_rpow_of_exponent_ge (s.pos i) h1
  have : γ ≤ k-b := min_le_left _ _
  linarith

variable {d : FlatCollar} (q : Sample d) {k : ℝ}

theorem Sample.component {S : Set (Set ℝ × Modes)} (hk : 0 < k) (h : d.ModeBoundOn k S)
    {p : ℕ → Set ℝ × Modes} (hp : ∀ᶠ i in atTop, p i ∈ S ∧ q.x i ∈ (p i).1)
    (m : ℕ → ℝ) :
    q.scale.Jet q.x k (fun i z => (p i).2 (q.n i) (z,m i)) := by
  obtain ⟨⟨η,hη,hs⟩,hb⟩ := h
  have hs' : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ ((p i).2 (q.n i)) (q.x i,m i) := by
    filter_upwards [q.levels hη.1,hp] with i hx hi
    exact hs _ hi.1 _ (q.ne i) _ ⟨hi.2,hx⟩
  refine ⟨hs'.mono (fun i hi => hi.comp (q.x i) (contDiffAt_id.prodMk contDiffAt_const)),?_⟩
  intro j
  apply Scale.ord_of_gamma hk
  intro γ h0 h1 hk'
  obtain ⟨C,-,e,he,h⟩ := hb 0 j γ h0 h1 hk'
  refine ⟨j.factorial*C,?_⟩
  filter_upwards [hs',hp,q.shrink he.1] with i hsi hi ht
  rw [mul_assoc]
  refine transverse_bound hsi ?_
  intro b hbj
  simpa only [pow_zero,one_mul] using! h _ ht _ hi.1 _ (q.ne i) (q.x i,m i)
    ⟨hi.2,q.lev i⟩ b hbj

theorem Sample.mode {f : Modes} (hk : 0 < k) (h : d.ModeBound k {f}) (m : ℕ → ℝ) :
    q.scale.Jet q.x k (fun i z => f (q.n i) (z,m i)) := by
  have h' : d.ModeBoundOn k {(univ,f)} := by
    obtain ⟨⟨η,hη,hs⟩,hb⟩ := h
    refine ⟨⟨η,hη,?_⟩,?_⟩
    · rintro p rfl n hn y hy
      exact hs _ rfl _ hn y hy.2
    · intro a j γ h0 h1 hk'
      obtain ⟨C,hC,e,he,hb⟩ := hb a j γ h0 h1 hk'
      refine ⟨C,hC,e,he,?_⟩
      rintro τ hτ p rfl n hn y hy
      exact hb τ hτ _ rfl n hn y hy.2
  exact q.component hk h' (p := fun _ => (univ,f))
    (Eventually.of_forall fun _ => ⟨rfl,trivial⟩) m

theorem Sample.freq_slow {f : Modes} (h : d.ModeBound 1 {f}) (hf : q.Big f) :
    q.scale.Ord 0 (fun i => (q.n i : ℂ)) := by
  have hm : q.scale.Ord 1 (fun i => (q.n i : ℂ) * q.amp f i) := by
    apply Scale.ord_of_gamma zero_lt_one
    intro γ h0 h1 hγ
    obtain ⟨C,-,e,he,hb⟩ := h.2 1 0 γ h0 h1 hγ
    refine ⟨C,?_⟩
    filter_upwards [q.shrink he.1] with i hi
    rw [norm_mul,Complex.norm_intCast]
    simpa only [pow_one,norm_iteratedFDeriv_zero] using!
      hb _ hi _ rfl _ (q.ne i) (q.x i,q.m i) (q.lev i) 0 le_rfl
  exact ((hm.mul hf.recip).weaken (by norm_num : (0 : ℝ) ≤ 1 + -1)).congr
    (Eventually.of_forall fun i => by simp [hf.1 i])

end QS.FrontierSeq
