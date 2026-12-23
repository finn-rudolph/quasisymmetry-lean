module

public import QS.Proofs.MomentFieldDependenceChart
import QS.Lib.MomentFieldCoefficientConst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Both affine cases `D = d`, `D = d r`

`IsChart.affine_false`: with `G = s + t ρ`, `s t = 0` the chart is
impossible. `B = K + (Ẏ + σ)(Y - rẎ) + μ E Ẏ` has `Ḃ = (Y - 2rẎ + μE - σr) Ÿ`,
`J = A + B - μ(E - r) Ẏ` and `((A + B)/w)˙ = (J/w)˙ + μ Ÿ/4`; at `s₀ = ord B` the first chart
equation gives `(r (B_s)')' = 0`, so `B_s` is constant (no algebraic primitive of `1/r`), and
the second gives `4 B_s ι G = -64 (a + b ρ) ω²`, impossible by degree in `ρ`.
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

variable {L κ : Type*} [Field L] [Algebra ℝ L] [Field κ] [Algebra ℝ κ]

namespace IsChart

variable [hL : CharZero L] [hκ : CharZero κ] {ord : L → ℚ} {coef : ℚ → L → κ} {δ : κ → κ}
  {d : L → L} {E K₀ σ μ a b : ℝ} {n : ℚ} {I r w Y N e Φ W : L}

/-- Both affine shapes of the leading coefficient of `Y`. -/
theorem affine_false (hX : IsChart ord coef δ d E K₀ σ μ a b n I r w Y N e Φ W) {s t : κ}
    (hs : δ s = 0) (ht : δ t = 0) (hG : coef (ord Y) Y = s + t * coef 0 r) (hst : s * t = 0) :
    False := by
  have ho := hX.ho
  have hc := hX.hc
  have hδ := hX.hδ
  have hd := hX.dot.deriv
  have hδρ := hX.delta_rho
  have hq0 := hX.Y_neg
  have hG0 := hX.G_ne
  have hι0 := hX.iota_ne
  have hω0 := hX.coef_w_ne
  have hιsq := hX.iota_sq
  have hw0 := hX.w_ne
  have hk : ∀ c ∈ IntermediateField.adjoin ℝ ({coef 0 I} : Set κ), δ c = 0 :=
    hδ.forall_mem_adjoin_I hX.delta_iota
  have hδG : δ (coef (ord Y) Y) = t := by
    rw [hG, hδ.add, hδ.mul, hs, ht, hδρ]
    ring
  -- the sign `ε` with `coef_q (Y - 2 r Ẏ) = ε G`
  obtain ⟨ε, hε2, hδε, hMc⟩ : ∃ ε : κ, ε * ε = 1 ∧ δ ε = 0 ∧
      coef (ord Y) Y - 2 * coef 0 r * t = ε * coef (ord Y) Y := by
    rcases mul_eq_zero.mp hst with h0 | h0
    · refine ⟨-1, by ring, by rw [hδ.neg, hδ.one, neg_zero], ?_⟩
      rw [hG, h0]
      ring
    · refine ⟨1, by ring, hδ.one, ?_⟩
      rw [hG, h0]
      ring
  have hε0 : ε ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hε2
    exact zero_ne_one hε2
  -- `B = K + (Ẏ + σ)(Y - rẎ) + μEẎ` and `M = Y - 2rẎ + μE - σr`
  obtain ⟨B, hB⟩ : ∃ B : L, B = algebraMap ℝ L K₀ + (d Y + algebraMap ℝ L σ) * (Y - r * d Y) +
      algebraMap ℝ L μ * algebraMap ℝ L E * d Y := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : L, M = Y - 2 * r * d Y + algebraMap ℝ L μ * algebraMap ℝ L E -
      algebraMap ℝ L σ * r := ⟨_, rfl⟩
  have hdr := hX.d_r
  have hdB : d B = M * d (d Y) := by
    rw [hB, hM]
    simp only [hd.add, hd.mul, hd.sub, hd.const, hdr]
    ring
  have hAM : chartA d I r Y N * M = -I * N * r * d B := by
    rw [hdB]
    unfold chartA
    ring
  have hw4 : algebraMap ℝ L E - r = w / 4 := by
    rw [hX.w_eq]
    ring
  have hJw : chartJ d (algebraMap ℝ L K₀) (algebraMap ℝ L σ) (algebraMap ℝ L μ) I r Y N / w =
      (chartA d I r Y N + B) / w - algebraMap ℝ L μ * d Y / 4 := by
    have e : chartJ d (algebraMap ℝ L K₀) (algebraMap ℝ L σ) (algebraMap ℝ L μ) I r Y N =
        chartA d I r Y N + B - algebraMap ℝ L μ * (algebraMap ℝ L E - r) * d Y := by
      rw [hB]
      unfold chartJ
      ring
    rw [e, hw4]
    field_simp
  have hF6 : d ((chartA d I r Y N + B) / w) * N =
      -64 * W + I * e * chartA d I r Y N * N + algebraMap ℝ L μ * d (d Y) * N / 4 := by
    have := hX.J_eq
    rw [hJw, hd.sub, hd.div_ofNat, hd.const_mul] at this
    linear_combination this
  -- orders of `M`
  have hge0 : ∀ f : L, OrdGe ord f 0 → OrdGe ord f (ord Y) := fun f hf => hf.mono hq0.le
  have hcr : OrdGe ord (2 * r) 0 :=
    (ho.ge_mul (hX.ge_ofNat 2) hX.ge_r).mono (by norm_num)
  have hc2r : coef 0 (2 * r) = 2 * coef 0 r := by
    rw [hc.coef_mul_of (hX.ge_ofNat 2) hX.ge_r (add_zero 0), hc.coef_ofNat]
  have hmuE : OrdGe ord (algebraMap ℝ L μ * algebraMap ℝ L E) 0 :=
    (ho.ge_mul (hX.ge_real μ) (hX.ge_real E)).mono (by norm_num)
  have hsr : OrdGe ord (algebraMap ℝ L σ * r) 0 :=
    (ho.ge_mul (hX.ge_real σ) hX.ge_r).mono (by norm_num)
  have h2rdY : OrdGe ord (2 * r * d Y) (ord Y) :=
    (ho.ge_mul hcr hX.ge_dY).mono (by linarith)
  have hMge : OrdGe ord M (ord Y) := by
    rw [hM]
    exact ho.ge_sub (ho.ge_add (ho.ge_sub hX.ge_Y h2rdY) (hge0 _ hmuE)) (hge0 _ hsr)
  have hMcoef : coef (ord Y) M = ε * coef (ord Y) Y := by
    rw [hM, hc.coef_sub, hc.add, hc.coef_sub, hc.coef_mul_of hcr hX.ge_dY (zero_add _), hc2r,
      hX.coef_dY, hδG, hc.coef_eq_zero_of_ordGe hmuE hq0, hc.coef_eq_zero_of_ordGe hsr hq0, ← hMc]
    ring
  obtain ⟨hM0, hMo⟩ := hc.ord_eq_of_coef hMge (by rw [hMcoef]; exact mul_ne_zero hε0 hG0)
  -- `B ≠ 0`, else `W = 0`
  have hW0 := hX.W_ne_ord
  have hB0 : B ≠ 0 := by
    intro hB0
    have hdd : d (d Y) = 0 := by
      have := hdB
      rw [hB0, hd.zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hM0
    have hA0 : chartA d I r Y N = 0 := by
      unfold chartA
      rw [hdd, mul_zero]
    have := hF6
    rw [hA0, hB0, hdd, add_zero, zero_div, hd.zero, zero_mul, mul_zero, zero_mul, mul_zero,
      zero_mul, zero_div, add_zero, add_zero] at this
    exact hW0.1 (by linear_combination this / 64)
  -- the leading coefficient `B_s` of `B`
  set s₀ := ord B with hs₀
  have hBge : OrdGe ord B s₀ := OrdGe.of_eq rfl
  have hBs0 : coef s₀ B ≠ 0 := hc.lead B hB0
  have hdBge : OrdGe ord (d B) s₀ := hX.dot.ge B s₀ hBge
  have hdBc : coef s₀ (d B) = δ (coef s₀ B) := hX.dot.top B s₀ hBge
  -- `A = -iNr Ḃ/M` has order `≥ s₀` and `A_s = ε ρ Ḃ_s`
  have hINr : OrdGe ord (-I * N * r) (ord Y) :=
    (ho.ge_mul (ho.ge_mul hX.ge_negI hX.ge_N) hX.ge_r).mono (by linarith)
  have hIN : OrdGe ord (-I * N) (ord Y) := (ho.ge_mul hX.ge_negI hX.ge_N).mono (by linarith)
  have hINrc : coef (ord Y) (-I * N * r) = -coef 0 I * (coef 0 I * coef (ord Y) Y) * coef 0 r := by
    rw [hc.coef_mul_of hIN hX.ge_r (add_zero _),
      hc.coef_mul_of hX.ge_negI hX.ge_N (zero_add _), hX.coef_negI, hX.sign]
  have hAeq : chartA d I r Y N = -I * N * r * d B / M := by
    rw [← hAM, mul_div_cancel_right₀ _ hM0]
  have hAge : OrdGe ord (chartA d I r Y N) s₀ := by
    rw [hAeq]
    exact (ho.ge_div (ho.ge_mul hINr hdBge) hM0).mono (by rw [hMo]; linarith)
  have hAc : coef s₀ (chartA d I r Y N) = ε * coef 0 r * δ (coef s₀ B) := by
    have h1 := hc.coef_mul_of hAge hMge (rfl : s₀ + ord Y = s₀ + ord Y)
    rw [hAM, hc.coef_mul_of hINr hdBge (add_comm _ _), hINrc, hdBc, hMcoef] at h1
    have h2 : (coef s₀ (chartA d I r Y N) - ε * coef 0 r * δ (coef s₀ B)) *
        (ε * coef (ord Y) Y) = 0 := by
      linear_combination -h1 - coef (ord Y) Y * coef 0 r * δ (coef s₀ B) * hιsq -
        coef 0 r * δ (coef s₀ B) * coef (ord Y) Y * hε2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (mul_ne_zero hε0 hG0))
  -- the terms of the second chart equation
  have hABw : OrdGe ord ((chartA d I r Y N + B) / w) s₀ :=
    (ho.ge_div (ho.ge_add hAge hBge) hw0).mono (by rw [hX.w_ord]; linarith)
  have hT1 : OrdGe ord (d ((chartA d I r Y N + B) / w) * N) (s₀ + ord Y) :=
    ho.ge_mul (hX.dot.ge _ _ hABw) hX.ge_N
  obtain ⟨he, -⟩ := hX.e_facts
  have hT2 : OrdGe ord (I * e * chartA d I r Y N * N) (s₀ - ord Y) :=
    (ho.ge_mul (ho.ge_mul (ho.ge_mul hX.ge_I he) hAge) hX.ge_N).mono (by linarith)
  have hddY : d (d Y) = d B / M := by
    rw [hdB, mul_div_cancel_left₀ _ hM0]
  have hT3 : OrdGe ord (algebraMap ℝ L μ * d (d Y) * N / 4) s₀ := by
    rw [hddY]
    refine (ho.ge_div (ho.ge_mul (ho.ge_mul (hX.ge_real μ) (ho.ge_div hdBge hM0)) hX.ge_N)
      (by norm_num : (4 : L) ≠ 0)).mono ?_
    rw [hMo, hX.four_ord]
    linarith
  have hWc0 : coef (-n) W ≠ 0 := by
    have := hc.lead W hW0.1
    rwa [hW0.2] at this
  -- `s₀ + q ≤ -n`, from the coefficient at `-n`
  have hle : s₀ + ord Y ≤ -n := by
    by_contra hlt
    have hlt' : -n < s₀ + ord Y := not_le.mp hlt
    have h := congrArg (coef (-n)) hF6
    rw [hc.add, hc.add, hc.coef_eq_zero_of_ordGe hT1 hlt',
      hc.coef_eq_zero_of_ordGe hT2 (by linarith), hc.coef_eq_zero_of_ordGe hT3 (by linarith),
      hc.coef_mul_of (ho.ge_neg (hX.ge_ofNat 64)) hX.W_ge (zero_add _), hc.coef_neg,
      hc.coef_ofNat] at h
    have h' : (64 : κ) * coef (-n) W = 0 := by linear_combination h
    exact hWc0 ((mul_eq_zero.mp h').resolve_left (by norm_num))
  -- The first chart equation at `s₀ + q`: `(ρ Ḃ_s)' = 0`, so `Ḃ_s = 0`
  have hΦ64 : OrdGe ord (64 * I * Φ) (1 - n) :=
    (ho.ge_mul (ho.ge_mul (hX.ge_ofNat 64) hX.ge_I) hX.Φ_ge).mono (by linarith)
  have hdA : OrdGe ord (d (chartA d I r Y N)) s₀ := hX.dot.ge _ _ hAge
  have h8 := congrArg (coef (s₀ + ord Y)) hX.A_eq
  rw [hc.coef_mul_of hdA hX.ge_N rfl, hX.dot.top _ _ hAge, hAc, hX.sign,
    hc.coef_eq_zero_of_ordGe hΦ64 (by linarith)] at h8
  have hρB : δ (coef 0 r * δ (coef s₀ B)) = 0 := by
    have e : δ (ε * coef 0 r * δ (coef s₀ B)) = ε * δ (coef 0 r * δ (coef s₀ B)) := by
      rw [mul_assoc, hδ.mul, hδε, zero_mul, zero_add]
    rw [e] at h8
    have := (mul_eq_zero.mp h8).resolve_right (mul_ne_zero hι0 hG0)
    exact (mul_eq_zero.mp this).resolve_left hε0
  have hδB : δ (coef s₀ B) = 0 :=
    hδ.deriv_eq_zero_of_deriv_mul_deriv hk hδρ (isAlgebraic_adjoin_I (hX.alg s₀ B)) hρB
  -- the second equation at `s₀ + q`: `4 B_s ι G / ω² = -64 W_{s₀+q}`
  have hwi : OrdGe ord w⁻¹ 0 := OrdGe.of_eq (by rw [ho.inv hw0, hX.w_ord, neg_zero])
  have hABc : coef s₀ ((chartA d I r Y N + B) / w) = coef s₀ B * (coef 0 w)⁻¹ := by
    rw [div_eq_mul_inv, hc.coef_mul_of (ho.ge_add hAge hBge) hwi (add_zero _), hc.add, hAc, hδB,
      hX.coef_w_inv]
    ring
  have hJc := congrArg (coef (s₀ + ord Y)) hF6
  rw [hc.coef_mul_of (hX.dot.ge _ _ hABw) hX.ge_N rfl, hX.dot.top _ _ hABw, hABc, hX.sign,
    hc.add, hc.add, hc.coef_eq_zero_of_ordGe hT2 (by linarith),
    hc.coef_eq_zero_of_ordGe hT3 (by linarith),
    hc.coef_mul_of (ho.ge_neg (hX.ge_ofNat 64)) (hX.W_ge.mono hle) (zero_add _), hc.coef_neg,
    hc.coef_ofNat, hδ.mul, hδB, hδ.inv hω0, hX.delta_omega] at hJc
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [hc.coef_eq_zero_of_ordGe hX.W_ge hlt] at hJc
    have h0 : coef s₀ B * (4 * ((coef 0 w)⁻¹ ^ 2 * (coef 0 I * coef (ord Y) Y))) = 0 := by
      linear_combination hJc
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact hBs0 h0
    · exact mul_ne_zero (by norm_num)
        (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hω0)) (mul_ne_zero hι0 hG0)) h0
  · rw [heq, hX.W_coef] at hJc
    refine hδ.affine_false hδρ (X := 4 * coef s₀ B * coef 0 I) (s := s) (t := t) (E := E)
      (a := a) (by rw [hδ.mul, hδ.mul, hδ.ofNat, hδB, hX.delta_iota]; ring) hs ht hX.b_ne ?_
    rw [← hG, ← hX.coef_w]
    have hωi := mul_inv_cancel₀ hω0
    linear_combination (coef 0 w) ^ 2 * hJc +
      (-4 * coef s₀ B * coef 0 I * coef (ord Y) Y * (coef 0 w * (coef 0 w)⁻¹ + 1)) * hωi

end IsChart

end QS.PeriodicMoment
