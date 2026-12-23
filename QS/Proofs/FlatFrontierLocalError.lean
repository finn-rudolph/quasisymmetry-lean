module

public import QS.Proofs.FlatFrontierReducedStep
import QS.Proofs.FlatFrontierEstimates
import QS.Proofs.FlatFrontierEstimatesRules
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Uniform errors restricted to arbitrary sets of allowed slopes,
modes and points. This includes the open slope components and the high-frequency tail after the
improved source estimate. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierStrip
open scoped ContDiff

abbrev Zone := ℝ → ℤ → Plane → Prop
abbrev Family := ℝ → Modes

def slopes (d : FlatCollar) (ε : ℝ) (k : ℤ × ℤ) : Zone :=
  fun r _ y => ∃ J, d.IsSlopeComponent ε k J r ∧ y.1 ∈ J

def tailZone (N : ℕ) : Zone := fun _ n _ => (N:ℝ) ≤ |(n:ℝ)|

abbrev NearOn (Ω : Zone) (P : ℝ → ℝ → ℤ → Plane → Prop) : Prop :=
  ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ r n, n ≠ 0 → ∀ y : Plane, Ω r n y → y.1 ∈ Icc 0 τ → P τ r n y

structure Err (d : FlatCollar) (Ω : Zone) (k : ℝ) (f : Family) : Prop where
  smooth : NearOn Ω fun _ r n y => ContDiffAt ℝ ∞ (f r n) y
  bound : ∀ a j : ℕ, ∀ γ ∈ Ioo (0:ℝ) 1, ∃ C : ℝ, 0 < C ∧ NearOn Ω fun τ r n y =>
    ∀ i ≤ j, |(n:ℝ)|^a * ‖iteratedFDeriv ℝ i (f r n) y‖ ≤ C * d.F τ ^ (k-γ)

variable {d : FlatCollar} {Ω Ξ : Zone} {k l : ℝ} {f g : Family}

namespace Err

theorem of_mode {a : Modes} (h : d.ModeBound k {a}) (hk : 1 ≤ k) :
    Err d Ω k (fun _ => a) := by
  obtain ⟨⟨η,hη,hs⟩,hb⟩ := h
  refine ⟨?_,fun b j γ hγ => ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hη.1] with τ hτ r n hn y _ hy
    exact hs _ rfl _ hn _ ⟨hy.1,hy.2.trans hτ.2⟩
  obtain ⟨C,hC,e,he,hu⟩ := hb b j γ hγ.1 hγ.2 (hγ.2.trans_le hk)
  exact ⟨C,hC,Filter.eventually_of_mem (Ioc_mem_nhdsGT he.1) fun _ hτ _ _ hn _ _ hy =>
    hu _ hτ _ rfl _ hn _ hy⟩

theorem restrict (hf : Err d Ω k f)
    (h : ∀ r n y, Ξ r n y → Ω r n y) : Err d Ξ k f := by
  refine ⟨hf.smooth.mono fun _ hs r n hn y hy => hs r n hn y (h _ _ _ hy),?_⟩
  intro a j γ hγ
  obtain ⟨C,hC,hb⟩ := hf.bound a j γ hγ
  exact ⟨C,hC,hb.mono fun _ hs r n hn y hy => hs r n hn y (h _ _ _ hy)⟩

theorem congr (hf : Err d Ω k f) (he : NearOn Ω fun _ r n y => g r n =ᶠ[𝓝 y] f r n) :
    Err d Ω k g := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.smooth,he] with τ hs hi r n hn y hy hx
    exact (hs r n hn y hy hx).congr_of_eventuallyEq (hi r n hn y hy hx)
  intro a j γ hγ
  obtain ⟨C,hC,hb⟩ := hf.bound a j γ hγ
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,he] with τ hu hi r n hn y hy hx i h
  rw [((hi r n hn y hy hx).iteratedFDeriv ℝ i).eq_of_nhds]
  exact hu r n hn y hy hx i h

theorem lower (hv : d.Valid) (hf : Err d Ω k f) (hk : l ≤ k) (hl : 1 ≤ l) : Err d Ω l f := by
  refine ⟨hf.smooth,fun a j γ hγ => ?_⟩
  obtain ⟨C,hC,hb⟩ := hf.bound a j γ hγ
  obtain ⟨η,hη,hh⟩ := d.F_small hv 1 one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,Ioc_mem_nhdsGT hη.1] with τ hu ht r n hn y hy hx i h
  refine (hu r n hn y hy hx i h).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact Real.rpow_le_rpow_of_exponent_ge'
    (d.F_nonneg_of_valid hv _ ⟨ht.1,ht.2.trans hη.2⟩) (hh _ ht)
    (sub_nonneg.mpr (hγ.2.le.trans hl)) (by linarith)

theorem add (hf : Err d Ω k f) (hg : Err d Ω k g) :
    Err d Ω k (fun r n y => f r n y + g r n y) := by
  refine ⟨?_,fun a j γ hγ => ?_⟩
  · filter_upwards [hf.smooth,hg.smooth] with τ hs ht r n hn y hy hx
    exact (hs r n hn y hy hx).add (ht r n hn y hy hx)
  obtain ⟨C,hC,hb⟩ := hf.bound a j γ hγ
  obtain ⟨D,hD,hb'⟩ := hg.bound a j γ hγ
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hb,hb',hf.smooth,hg.smooth] with τ hu hv hs ht r n hn y hy hx i hi
  change _ * ‖iteratedFDeriv ℝ i (f r n + g r n) y‖ ≤ _
  rw [iteratedFDeriv_add_apply (contDiffAt_infty.mp (hs r n hn y hy hx) i) (contDiffAt_infty.mp (ht r n hn y hy hx) i),add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (hu r n hn y hy hx i hi) (hv r n hn y hy hx i hi)

end Err
end QS.FrontierRows
