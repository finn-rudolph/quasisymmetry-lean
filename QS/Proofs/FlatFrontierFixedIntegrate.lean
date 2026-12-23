module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic

/-! **Final integration for a fixed mode.**

For a fixed mode the estimate `BodyEstimate` bounds the transverse derivatives of the
amplitudes at the level `ξ` by `C ξ⁻¹ (Y₀(ξ) + E_ξ)`, with `Y₀(ξ)` the largest amplitude at
that level. One can integrate from the join, `Y₀(ξ) ≤ C ∫₀^ξ (Y₀ + E_t) dt / t`, and absorb
with `y* = sup ξ^{-M} Y₀(ξ)`, finite because the fields are flat at the join, and `M > 2C`.

Here we avoid integrating suprema.
* `norm_le_of_deriv_le_pow`: one function, `‖f'(t)‖ ≤ c t^{M-1}` on `(0, ξ]` and
  `‖f t‖ ≤ K t^M` give `‖f ξ‖ ≤ (c/M) ξ^M` (the fencing theorem on `[δ, ξ]`, then `δ → 0`);
* `flat_integration`: the family version. A bound `a t^M` improves to `((a + D)/2) t^M`; from
  the a priori bound `K t^M` the iteration converges to `D t^M`. The bound `A` in the
  hypothesis plays the part of `Y₀(t)`: any bound of all amplitudes at the level `t`. -/

public section

namespace QS.FlatFixed

open Set Filter Topology

/-- One amplitude: a derivative bound `c t^{M-1}` on `(0, ξ]` and an a priori bound `K t^M` give
`‖f ξ‖ ≤ (c/M) ξ^M`. -/
theorem norm_le_of_deriv_le_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {ξ c K : ℝ} {M : ℕ} (hM : 1 ≤ M) (hξ : 0 < ξ)
    (hc : 0 ≤ c) (h0 : ∀ t ∈ Icc 0 ξ, ‖f t‖ ≤ K * t ^ M)
    (hd : ∀ t ∈ Ioc 0 ξ, DifferentiableAt ℝ f t)
    (hb : ∀ t ∈ Ioc 0 ξ, ‖deriv f t‖ ≤ c * t ^ (M - 1)) :
    ‖f ξ‖ ≤ c / M * ξ ^ M := by
  have hM0 : (M : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  -- the bound on `[δ, ξ]` for every `δ ∈ (0, ξ)`
  have hδ : ∀ δ ∈ Ioo 0 ξ, ‖f ξ‖ ≤ K * δ ^ M + c / M * ξ ^ M := by
    intro δ hδ
    set B : ℝ → ℝ := fun t => ‖f δ‖ + c / M * (t ^ M - δ ^ M) with hBdef
    have hB : ∀ t, HasDerivAt B (c * t ^ (M - 1)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => t ^ M - δ ^ M) ((M : ℝ) * t ^ (M - 1)) t := by
        simpa using (hasDerivAt_pow M t).sub_const (δ ^ M)
      have h2 := (h1.const_mul (c / M)).const_add ‖f δ‖
      convert h2 using 1
      field_simp
    have hsub : Icc δ ξ ⊆ Ioc 0 ξ := fun t ht => ⟨hδ.1.trans_le ht.1, ht.2⟩
    have hcont : ContinuousOn f (Icc δ ξ) := fun t ht =>
      (hd t (hsub ht)).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Ico δ ξ, HasDerivWithinAt f (deriv f t) (Ici t) t := fun t ht =>
      (hd t (hsub (Ico_subset_Icc_self ht))).hasDerivAt.hasDerivWithinAt
    have hbound : ∀ t ∈ Ico δ ξ, ‖deriv f t‖ ≤ c * t ^ (M - 1) := fun t ht =>
      hb t (hsub (Ico_subset_Icc_self ht))
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont hderiv
      (B := B) (by simp [hBdef]) hB hbound ⟨hδ.2.le, le_rfl⟩
    have hfδ := h0 δ ⟨hδ.1.le, hδ.2.le⟩
    have hδM : 0 ≤ c / M * δ ^ M := by
      have : (0 : ℝ) ≤ M := by positivity
      exact mul_nonneg (div_nonneg hc this) (pow_nonneg hδ.1.le M)
    simp only [hBdef] at key
    nlinarith
  -- `δ → 0`
  have hlim : Tendsto (fun δ : ℝ => K * δ ^ M + c / M * ξ ^ M) (𝓝[>] 0)
      (𝓝 (K * 0 ^ M + c / M * ξ ^ M)) :=
    ((((continuous_pow M).tendsto 0).const_mul K).add_const _).mono_left nhdsWithin_le_nhds
  have hM' : M ≠ 0 := by omega
  rw [zero_pow hM', mul_zero, zero_add] at hlim
  exact ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT hξ) fun δ hδ' => hδ δ hδ')

/-- One step of the absorption: a bound `a t^M` of the whole family becomes
`((a + D)/2) t^M`. -/
theorem flat_integration_step {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → ℝ → E} {τ C D K a : ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hCM : 2 * C ≤ M) (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hflat : ∀ i, ∀ t ∈ Icc 0 τ, ‖f i t‖ ≤ K * t ^ M)
    (hdiff : ∀ i, ∀ t ∈ Ioc 0 τ, DifferentiableAt ℝ (f i) t)
    (hbody : ∀ t ∈ Ioc 0 τ, ∀ A : ℝ, (∀ i, ‖f i t‖ ≤ A) →
      ∀ i, ‖deriv (f i) t‖ ≤ C * t⁻¹ * (A + D * t ^ M))
    (hcur : ∀ i, ∀ t ∈ Icc 0 τ, ‖f i t‖ ≤ a * t ^ M) :
    ∀ i, ∀ t ∈ Icc 0 τ, ‖f i t‖ ≤ (a + D) / 2 * t ^ M := by
  intro i t ht
  rcases ht.1.eq_or_lt with h0 | hpos
  · subst h0
    have := hflat i 0 ht
    have hM' : M ≠ 0 := by omega
    rw [zero_pow hM', mul_zero] at this ⊢
    exact this
  · have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hb : ∀ s ∈ Ioc 0 t, ‖deriv (f i) s‖ ≤ C * (a + D) * s ^ (M - 1) := by
      intro s hs
      have hsτ : s ∈ Ioc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
      have h := hbody s hsτ (a * s ^ M) (fun j => hcur j s ⟨hs.1.le, hsτ.2⟩) i
      have hpow : s⁻¹ * s ^ M = s ^ (M - 1) := by
        have : s ^ M = s * s ^ (M - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [this, ← mul_assoc, inv_mul_cancel₀ hs.1.ne', one_mul]
      calc ‖deriv (f i) s‖ ≤ C * s⁻¹ * (a * s ^ M + D * s ^ M) := h
        _ = C * (a + D) * (s⁻¹ * s ^ M) := by ring
        _ = C * (a + D) * s ^ (M - 1) := by rw [hpow]
    have h1 := norm_le_of_deriv_le_pow hM hpos (by positivity)
      (fun s hs => hflat i s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hdiff i s ⟨hs.1, hs.2.trans ht.2⟩) hb
    refine h1.trans ?_
    have htM : 0 ≤ t ^ M := pow_nonneg hpos.le M
    have hcoef : C * (a + D) / M ≤ (a + D) / 2 := by
      have hM0 : (0 : ℝ) < M := by linarith
      rw [div_le_div_iff₀ hM0 (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoef htM

/-- **Final integration for a fixed mode.** A family of amplitudes,
flat at the join (`‖f i t‖ ≤ K t^M`), whose transverse derivatives at each level `t` are bounded
by `C t⁻¹ (A + D t^M)` whenever all amplitudes at that level are bounded by `A`, is bounded by
`D t^M`, provided `M ≥ 2C`. -/
theorem flat_integration {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → ℝ → E} {τ C D K : ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hCM : 2 * C ≤ M) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hflat : ∀ i, ∀ t ∈ Icc 0 τ, ‖f i t‖ ≤ K * t ^ M)
    (hdiff : ∀ i, ∀ t ∈ Ioc 0 τ, DifferentiableAt ℝ (f i) t)
    (hbody : ∀ t ∈ Ioc 0 τ, ∀ A : ℝ, (∀ i, ‖f i t‖ ≤ A) →
      ∀ i, ‖deriv (f i) t‖ ≤ C * t⁻¹ * (A + D * t ^ M)) :
    ∀ i, ∀ t ∈ Icc 0 τ, ‖f i t‖ ≤ D * t ^ M := by
  set K' := max K D with hK'
  have hK'D : D ≤ K' := le_max_right _ _
  set a : ℕ → ℝ := fun k => D + (K' - D) * (1 / 2) ^ k with hadef
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have : 0 ≤ (K' - D) * (1 / 2 : ℝ) ^ k := mul_nonneg (by linarith) (by positivity)
    simp only [hadef]; linarith
  have hall : ∀ k, ∀ i, ∀ t ∈ Icc 0 τ, ‖f i t‖ ≤ a k * t ^ M := by
    intro k
    induction k with
    | zero =>
      intro i t ht
      have : a 0 = K' := by simp [hadef]
      rw [this]
      exact (hflat i t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.1 M))
    | succ k ih =>
      have h := flat_integration_step hM hCM hC hD (ha0 k) hflat hdiff hbody ih
      intro i t ht
      have : a (k + 1) = (a k + D) / 2 := by
        simp only [hadef, pow_succ]; ring
      rw [this]
      exact h i t ht
  intro i t ht
  have hlim : Tendsto (fun k => a k * t ^ M) atTop (𝓝 (D * t ^ M)) := by
    have h2 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 := ((h2.const_mul (K' - D)).const_add D).mul_const (t ^ M)
    simpa [hadef] using h3
  exact ge_of_tendsto' hlim fun k => hall k i t ht

end QS.FlatFixed

end
