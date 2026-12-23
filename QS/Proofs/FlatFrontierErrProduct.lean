module

public import QS.Proofs.FlatFrontierWeights
import QS.Proofs.FlatFrontierEstimates
import QS.Proofs.FlatFrontierEstimatesRules
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! On a slope component H is small by `H_on_active`. Its product with the
unscaled slow coordinate can be absorbed by the quadratic error before
forming the reduced rows. -/

public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierStrip FrontierSeq FrontierOrbit FlatFixed
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {k : ℤ × ℤ} {Ω : Zone}
    {f : Family} {a : ℝ}

theorem Err.D (hf : Err d Ω a f) :
    Err d Ω a (fun r n y => Complex.I*n*f r n y) :=
  hf.scalar (b := 1) (c := fun _ n => Complex.I * n) (by
    intro r n _
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,pow_one])

theorem Err.power (hf : Err d Ω a f) (j : ℕ) :
    Err d Ω a (fun r n y => freq n ^ j * f r n y) := by
  apply hf.scalar (b := 0) (c := fun _ n => freq n ^ j)
  intro r n hn
  rw [norm_pow,pow_zero]
  exact pow_le_one₀ (norm_nonneg _) (by simpa [disk,Metric.mem_closedBall] using freq_disk hn)

include hv

theorem Err.product {J : Set ℝ} {g : Signal}
    (hg : d.BoundOn 1 {(J,g)}) (hf : Err d Ω 1 f) (hr : ∀ r n y, Ω r n y → y.1 ∈ J) :
    Err d Ω 2 (fun r n y => g (embed y) * f r n y) := by
  obtain ⟨u,hu,hu'⟩ := hg.1
  have hs : NearOn Ω fun _ _ _ y => ContDiffAt ℝ ∞ g (embed y) := by
    filter_upwards [Ioc_mem_nhdsGT hu.1] with τ ht r n hn y hy hx
    exact hu' _ rfl _ ⟨⟨hx.1,hx.2.trans ht.2⟩,trivial⟩ (hr _ _ _ hy)
  refine ⟨?_,fun a j γ hγ => ?_⟩
  · filter_upwards [hf.smooth,hs] with τ h₁ h₂ r n hn y hy hx
    exact ((h₂ r n hn y hy hx).comp _ embed.contDiff.contDiffAt).mul (h₁ _ _ hn _ hy hx)
  have he : γ/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos hγ.1,by linarith [hγ.2]⟩
  obtain ⟨C,hC,hb⟩ := hf.bound a j (γ/2) he
  obtain ⟨K,hK,s,hs',hb'⟩ := hg.2 j _ he.1 he.2 he.2
  refine ⟨2^j * ((j.factorial * K) * C),by positivity,?_⟩
  filter_upwards [hb,hf.smooth,hs,Ioc_mem_nhdsGT hs'.1] with τ h₁ h₂ h₃ ht r n hn y hy hx i hi
  have h0 := d.F_nonneg_of_valid hv _ ⟨ht.1,ht.2.trans hs'.2⟩
  have hn' := pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hn : (n:ℝ) ≠ 0)) a
  have hi' (l) (hl : l ≤ i) : ‖iteratedFDeriv ℝ l (f r n) y‖ ≤
      (C * d.F τ ^ (1-γ/2)) / |(n:ℝ)|^a := by
    rw [le_div_iff₀ hn',mul_comm]
    exact h₁ _ _ hn _ hy hx l (hl.trans hi)
  have hg' := h₃ r n hn y hy hx
  have hh (l) (hl : l ≤ i) : ‖iteratedFDeriv ℝ l (g ∘ embed) y‖ ≤
      j.factorial * (K * d.F τ ^ (1-γ/2)) := by
    refine (restrict_norm embed_le hg' (fun b h => hb' _ ht _ rfl _ ⟨hx,trivial⟩
      (hr _ _ _ hy) b (h.trans (hl.trans hi)))).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le (hl.trans hi)) (by positivity)
  have hmul := norm_iteratedFDeriv_mul_le_of_bounds i (hg'.comp _ embed.contDiff.contDiffAt)
    (h₂ r n hn y hy hx) hh hi'
  refine (mul_le_mul_of_nonneg_left hmul hn'.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) (by positivity)) hn'.le).trans ?_
  rw [show (2:ℝ)-γ = (1-γ/2)+(1-γ/2) by ring,
    Real.rpow_add_of_nonneg h0 (by linarith [he.2]) (by linarith [he.2])]
  exact le_of_eq (by field_simp)

end QS.FrontierRows
