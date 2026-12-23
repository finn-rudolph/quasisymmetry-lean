module

public import QS.Proofs.ZeroJoinHighTail
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp

/-! Compactness and the order of the cutoff, tolerance and width. -/

@[expose] public section

namespace QS.Meridian.High

open Set Filter Topology Fixed

theorem rapid_limit {F : ℝ → ℝ} (h : Rapid F) : Tendsto F (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.mono_right nhdsWithin_le_nhds)
    (Eventually.of_forall h.nonneg) ?_
  simpa only [pow_one,id_eq] using h.small 1

variable {S C U : Set E3} {f : Meridian} {D : ℝ → Set E3}
    {v B : E3 → E3} {Ψ H : E3 → ℝ}

structure Uniform (f : Meridian) (S C U : Set E3) (D : ℝ → Set E3)
    (v B : E3 → E3) (Ψ H : E3 → ℝ) : Prop where
  data : Inputs f S C U D v B Ψ H
  inv : ∀ ε, ∀ x ∈ D ε, ∀ φ, rotatePoint f.o f.e φ x ∈ D ε
  div : ∀ z ∈ U, divergence v z = 0
  compact : IsCompact S
  inside : S ⊆ U
  tests : ∀ z ∈ S, Tests f z

namespace Uniform

variable (h : Uniform f S C U D v B Ψ H)
include h

theorem power :
    ∃ k : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ D ε, ∀ n : ℤ, n ≠ 0 → (k:ℤ) ≤ |n| →
      Passed f v (amplitude D v ε) x k n := by
  let F := amplitude D v
  obtain ⟨M,hM,hreach⟩ := h.data.slabs.reach
  by_contra hn
  have fail (k : ℕ) : ∃ ε ∈ Ioc (0:ℝ) (1/(k+1:ℝ)), ∃ x ∈ D ε, ∃ n : ℤ,
      n ≠ 0 ∧ (k:ℤ) ≤ |n| ∧ ¬ Passed f v (F ε) x k n ∧
        ∃ y ∈ S, ‖x-y‖ ≤ M*ε := by
    by_contra he
    apply hn
    refine ⟨k,?_⟩
    filter_upwards [hreach,Ioc_mem_nhdsGT (show 0 < 1/(k+1:ℝ) by positivity)] with ε ha hε
    intro x hx n hn hk
    obtain ⟨y,hy,hd,-⟩ := ha x hx
    exact by_contra fun hp => he ⟨ε,hε,x,hx,n,hn,hk,hp,y,hy,hd⟩
  choose ε hε x hx n hn₀ hn₁ bad y hy hdist using fail
  have hpos (j) : 0 < F (ε j) :=
    (h.data.estimates.rapid.nonneg _).lt_of_ne fun he =>
      bad j (by unfold F; rw [← he]; exact passed_zero _ _ _ _ _)
  have he : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun j => (hε j).1.le) (fun j => (hε j).2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have he' : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨he,Eventually.of_forall fun j => (hε j).1⟩
  obtain ⟨z,hz,k,hk,hz'⟩ := h.compact.tendsto_subseq hy
  have ht := hk.tendsto_atTop
  have hx' : Tendsto (x ∘ k) atTop (𝓝 z) := by
    have hd : Tendsto (fun j => dist (x j) (y j)) atTop (𝓝 0) := by
      simp only [dist_eq_norm]
      exact squeeze_zero (fun j => norm_nonneg _) hdist (by simpa using he.const_mul M)
    exact hz'.congr_dist (by
      simpa only [Function.comp_def,dist_comm] using hd.comp ht)
  have hfreq : Tendsto (fun j => |(n j : ℝ)|) atTop atTop := by
    refine tendsto_atTop_mono (f := (fun j : ℕ => (j:ℝ))) ?_ tendsto_natCast_atTop_atTop
    intro j
    exact_mod_cast hn₁ j
  let b : Plane := {
    f := f
    U := U
    reg := h.data.regular
    x := x ∘ k
    z := z
    inside := fun j => h.data.slabs.inside (h.data.slabs.subset _ (hx _))
    center := h.inside hz
    tends := hx'
    b := ⟨F ∘ (ε ∘ k),fun j => hpos _,(rapid_limit h.data.estimates.rapid).comp (he'.comp ht)⟩ }
  let s : Sample := ⟨b,S,C,D,v,H,B,Ψ,h.data,h.inv,ε ∘ k,fun _ => hx _,he'.comp ht,fun _ => rfl⟩
  obtain ⟨j,hj⟩ := s.tail h.div (h.tests z hz) ht (n := n ∘ k) (fun _ => hn₀ _) (hfreq.comp ht)
  exact bad (k j) hj

theorem zero_mode {ε : ℝ} (hz : amplitude D v ε = 0) {x} (hx : x ∈ D ε)
    (n : ℤ) {g : E3 → ℝ} (hg : g ∈ [f.y v,f.d v,f.u v]) :
    ‖f.mode g x n‖ ≤ 0 := by
  have hv (φ : ℝ) : v (rotatePoint f.o f.e φ x) = 0 :=
    norm_le_zero_iff.mp (hz ▸ (h.data.slabs.amplitude_bounds h.data.smooth_v.continuousOn ε).2
      _ (h.inv _ _ hx φ))
  apply norm_fourierCoeffOn_le (h := fun φ => (g (rotatePoint f.o f.e φ x) : ℂ)) _ n
  intro φ _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp [y,d,u,a,hv]

theorem scalar {k : ℕ} {ε r : ℝ} {x} (hx : x ∈ D ε)
    {n : ℤ} (hn : n ≠ 0)
    (hf : amplitude D v ε ^ (1/((k:ℝ)+1)) ≤ r)
    (hp : Passed f v (amplitude D v ε) x k n)
    (g : E3 → ℝ) (hg : g ∈ [f.y v,f.d v,f.u v]) :
    ‖f.mode g x n‖ ≤ r / (n:ℝ)^2 * amplitude D v ε := by
  rcases (h.data.estimates.rapid.nonneg ε).eq_or_lt with he|he
  · rw [← he,mul_zero]; exact h.zero_mode he.symm hx n hg
  have h₁ := hp g hg
  rw [weight,cost,norm_mul,norm_mul,norm_pow,freq_norm,sq_abs,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos he _),Real.rpow_neg he.le,coeff,
    norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)] at h₁
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h₂ : ‖f.mode g x n‖ ≤ amplitude D v ε ^ (1/((k:ℝ)+1)) / (n:ℝ)^2 * amplitude D v ε := by
    have h₀ := Real.rpow_pos_of_pos he (1/((k:ℝ)+1))
    field_simp at h₁ ⊢
    rw [le_div_iff₀ (sq_pos_of_ne_zero hn'),mul_comm]
    exact h₁
  exact h₂.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hf (sq_nonneg _)) he.le)

theorem cartesian :
    ∃ k : ℕ, ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ M : ℝ,
      (∀ y ∈ D ε, ∀ i, |v y i| ≤ M) → ∀ x ∈ D ε, ∀ i, ∀ n : ℤ, n ≠ 0 → (k : ℤ) ≤ |n| →
        ‖azimuthalMode f.o f.e v x i n‖ ≤ η*M/(n:ℝ)^2 := by
  obtain ⟨k,hk⟩ := h.power
  obtain ⟨L,hL,hb⟩ := h.data.transfer
  refine ⟨k,fun η hη => ?_⟩
  have ha : 0 < 1/((k:ℝ)+1) := by positivity
  have ht : Tendsto (fun ε => amplitude D v ε ^ (1/((k:ℝ)+1))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne',Function.comp_def] using
      (Real.continuousAt_rpow_const 0 _ (.inr ha.le)).tendsto.comp
        (rapid_limit h.data.estimates.rapid)
  have hr : 0 < η/L := div_pos hη hL
  obtain ⟨ε₀,hε₀,hε⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hk.and (ht.eventually (gt_mem_nhds hr)))
  refine ⟨ε₀,hε₀,fun ε he M hM x hx i n hn hn' => ?_⟩
  obtain ⟨hp,hf⟩ := hε he
  have hm := h.scalar hx hn (le_of_lt hf) (hp x hx n hn hn')
  have hu := hb ε M hM x hx n (η/L/(n:ℝ)^2) (by positivity)
    (hm _ (by simp)) (hm _ (by simp)) (hm _ (by simp)) i
  rwa [← mul_div_assoc,mul_div_cancel₀ _ hL.ne',div_mul_eq_mul_div] at hu

end Uniform
end QS.Meridian.High
