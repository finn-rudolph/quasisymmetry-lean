module

public import QS.Proofs.MomentFieldDependenceChart
import QS.Lib.MomentFieldCoefficientConst
import QS.Lib.MomentFieldPlace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The square-root case `D = d √r`

`IsChart.root_false`: with `G² = -4 c ρ`, `c ≠ 0` constant the chart is
impossible. Use `U = Y²/r`, `B = U̇/2`, `j = N/(iY) = -iN/Y`:

* `A + U/4 = w²/(1+j) + j(rB + r²Ḃ) - j r²B²/U` and
  `J = K + (A + U/4) - r²B²/U + (σ+μ)Y/2 + (μ-σ)r²B/Y`; `Ȧ = -B/2 + (A + U/4)˙`;
* `B_{2ℓ} = 0` since `U_{2ℓ} = -4c` is constant; `ord B ≥ min(0, 1 - n - q)`, `q = ord Y`,
  else `𝓛 B_s = 0` and `B_s = 0` (`eq_zero_of_euler`);
* only top coefficients of `Y` enter: `(Y/w)˙ = Y(w + 8r)/(2rw²) + rB/(Yw)`, so the `(σ+μ)`-term
  of the second chart equation has exact order `2q`. Comparing orders `2q` and `-n` gives
  `ℓ ≥ n` (the case `2ℓ = n` by degree in `ρ`, `affine_false`) and `σ + μ = 0`;
* `𝓛 B₀ = 4w`, `B₀ = 32E - 32ρ/7` (`euler_linear`), and in order `q` the second chart equation
  gives `P ι G = -64 W_ℓ ω²` with `P` of degree two in `ρ` (leading coefficient
  `-192/7`): `P = 0` if `ℓ > n`; if `ℓ = n`, `G ∈ ℂ(c)(ρ)` against `G² = -4cρ`
  (`sq_ne_mul_of_mem_adjoin`).
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

variable {L κ : Type*} [Field L] [Algebra ℝ L] [Field κ] [Algebra ℝ κ]

namespace IsChart

variable [hL : CharZero L] [hκ : CharZero κ] {ord : L → ℚ} {coef : ℚ → L → κ} {δ : κ → κ}
  {d : L → L} {E K₀ σ μ a b : ℝ} {n : ℚ} {I r w Y N e Φ W : L}

/-- The square-root shape of the leading coefficient of `Y`. -/
theorem root_false (hX : IsChart ord coef δ d E K₀ σ μ a b n I r w Y N e Φ W) {c : κ}
    (hcδ : δ c = 0) (hc0 : c ≠ 0)
    (hsq : coef (ord Y) Y ^ 2 = -4 * c * coef 0 r)
    (hA : coef 0 r * coef (ord Y) Y * δ (δ (coef (ord Y) Y)) = c)
    (h3 : 3 * ord Y < -n) : False := by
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
  have hr0 := hX.r_ne
  have hY0 := hX.Y_ne
  have hn := hX.n_pos
  have hdr := hX.d_r
  have hρ0 : coef 0 r ≠ 0 := by
    have := hc.lead r hr0
    rwa [hX.r_ord] at this
  have hk : ∀ x ∈ IntermediateField.adjoin ℝ ({coef 0 I} : Set κ), δ x = 0 :=
    hδ.forall_mem_adjoin_I hX.delta_iota
  have h2o : ord (2 : L) = 0 := by
    have := hX.real 2 (by norm_num)
    rwa [map_ofNat] at this
  have hW0 := hX.W_ne_ord
  have hWc0 : coef (-n) W ≠ 0 := by
    have := hc.lead W hW0.1
    rwa [hW0.2] at this
  have hab : algebraMap ℝ κ a + algebraMap ℝ κ b * coef 0 r ≠ 0 := by
    rw [← hX.W_coef]
    exact hWc0
  have hΦ64 : OrdGe ord (64 * I * Φ) (1 - n) :=
    (ho.ge_mul (ho.ge_mul (hX.ge_ofNat 64) hX.ge_I) hX.Φ_ge).mono (by linarith)
  -- `U = Y²/r`, `B = U̇/2`, `j = N/(iY) = -iN/Y`, `A + U/4`
  obtain ⟨U, hU⟩ : ∃ U : L, U = Y ^ 2 / r := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : L, B = d U / 2 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : L, j = -I * N / Y := ⟨_, rfl⟩
  obtain ⟨A4, hA4⟩ : ∃ A4 : L, A4 = chartA d I r Y N + U / 4 := ⟨_, rfl⟩
  have hdY : d Y = r * B / Y + Y / (2 * r) := by
    rw [hB, hU, hd.div hr0, hd.sq, hdr]
    field_simp
    ring
  have hddY : d (d Y) = -Y / (4 * r ^ 2) + (B + r * d B) / Y - r ^ 2 * B ^ 2 / Y ^ 3 := by
    have e1 : d (r * B / Y) = (d (r * B) * Y - r * B * d Y) / Y ^ 2 := hd.div hY0
    have e2 : d (Y / (2 * r)) = (d Y * (2 * r) - Y * d (2 * r)) / (2 * r) ^ 2 :=
      hd.div (mul_ne_zero two_ne_zero hr0)
    rw [hdY, hd.add, e1, e2, hd.mul, hd.mul, hd.ofNat 2, hdr, hdY]
    field_simp
    ring
  have hAj : chartA d I r Y N = -j * U / 4 + j * (r * B + r ^ 2 * d B) -
      j * r ^ 2 * B ^ 2 / U := by
    unfold chartA
    rw [hddY, hj, hU]
    field_simp
    ring
  have hjY : j * Y = -I * N := by
    rw [hj]
    field_simp
  have hUr : U * r = Y ^ 2 := by
    rw [hU]
    field_simp
  have h1j : U * (1 - j) * (1 + j) = 4 * w ^ 2 := by
    have h : (U * (1 - j) * (1 + j) - 4 * w ^ 2) * r = 0 := by
      linear_combination (1 - j ^ 2) * hUr - (j * Y - I * N) * hjY + hX.N_sq - N ^ 2 * hX.I_sq
    linear_combination (mul_eq_zero.mp h).resolve_right hr0
  -- orders of `j`, `1 + j`
  have hIN : OrdGe ord (-I * N) (ord Y) := (ho.ge_mul hX.ge_negI hX.ge_N).mono (by linarith)
  have hINc : coef (ord Y) (-I * N) = coef (ord Y) Y := by
    rw [hc.coef_mul_of hX.ge_negI hX.ge_N (zero_add _), hX.coef_negI, hX.sign]
    linear_combination (-coef (ord Y) Y) * hιsq
  have hjge : OrdGe ord j 0 := by
    rw [hj]
    exact (ho.ge_div hIN hY0).mono (by linarith)
  have hjc : coef 0 j = 1 := by
    have h1 := hc.coef_mul_of hjge hX.ge_Y (zero_add _)
    rw [hjY, hINc] at h1
    have : (coef 0 j - 1) * coef (ord Y) Y = 0 := by linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hG0)
  have h1jge : OrdGe ord (1 + j) 0 := ho.ge_add (OrdGe.of_eq ho.one) hjge
  have h1jc : coef 0 (1 + j) = 2 := by
    rw [hc.add, hc.coef_one, hjc]
    norm_num
  obtain ⟨h1j0, h1jo⟩ := hc.ord_eq_of_coef h1jge (by rw [h1jc]; norm_num)
  have hinvge : OrdGe ord (1 + j)⁻¹ 0 := OrdGe.of_eq (by rw [ho.inv h1j0, h1jo, neg_zero])
  have hinvc : coef 0 (1 + j)⁻¹ = 1 / 2 := by
    have h := hc.coef_mul_of h1jge hinvge (add_zero 0)
    rw [mul_inv_cancel₀ h1j0, hc.coef_one, h1jc] at h
    linear_combination (-1 / 2 : κ) * h
  have hw1j : w ^ 2 * (1 + j)⁻¹ = U * (1 - j) / 4 := by
    have e : w ^ 2 = U * (1 - j) / 4 * (1 + j) := by linear_combination (-1 / 4 : L) * h1j
    rw [e, mul_assoc, mul_inv_cancel₀ h1j0, mul_one]
  have hA4e : A4 = w ^ 2 * (1 + j)⁻¹ + j * (r * B + r ^ 2 * d B) - j * r ^ 2 * B ^ 2 / U := by
    rw [hA4, hAj, hw1j]
    ring
  have hdA : d (chartA d I r Y N) = -B / 2 + d A4 := by
    have e : chartA d I r Y N = A4 - U / 4 := by
      rw [hA4]
      ring
    rw [e, hd.sub, hd.div_ofNat, show d U = 2 * B by rw [hB]; ring]
    ring
  -- `J = K + (A + U/4) - r²B²/U + (σ + μ)Y/2 + (μ - σ)r²B/Y`
  have hJ : chartJ d (algebraMap ℝ L K₀) (algebraMap ℝ L σ) (algebraMap ℝ L μ) I r Y N =
      algebraMap ℝ L K₀ + A4 - r ^ 2 * B ^ 2 / U +
        (algebraMap ℝ L σ + algebraMap ℝ L μ) * Y / 2 +
        (algebraMap ℝ L μ - algebraMap ℝ L σ) * r ^ 2 * B / Y := by
    have e : chartA d I r Y N = A4 - U / 4 := by
      rw [hA4]
      ring
    unfold chartJ
    rw [e, hdY, hU]
    field_simp
    ring
  obtain ⟨J', hJ'⟩ : ∃ J' : L, J' = algebraMap ℝ L K₀ + A4 - r ^ 2 * B ^ 2 / U +
      (algebraMap ℝ L μ - algebraMap ℝ L σ) * r ^ 2 * B / Y := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P1 : L, P1 = Y * (w + 8 * r) / (2 * r * w ^ 2) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2 : L, P2 = r * B / (Y * w) := ⟨_, rfl⟩
  have hdw : d w = -4 := by
    rw [hX.w_eq, hd.mul, hd.ofNat 4, hd.sub, hd.const, hdr]
    ring
  have hdYw : d (Y / w) = P1 + P2 := by
    rw [hd.div hw0, hdw, hdY, hP1, hP2]
    field_simp
    ring
  have hF : d (J' / w) * N + algebraMap ℝ L ((σ + μ) / 2) * (P1 * N) +
      algebraMap ℝ L ((σ + μ) / 2) * (P2 * N) = -64 * W + I * e * chartA d I r Y N * N := by
    have e : chartJ d (algebraMap ℝ L K₀) (algebraMap ℝ L σ) (algebraMap ℝ L μ) I r Y N / w =
        J' / w + algebraMap ℝ L ((σ + μ) / 2) * (Y / w) := by
      rw [hJ, hJ']
      simp only [map_div₀, map_add, map_ofNat]
      ring
    have := hX.J_eq
    rw [e, hd.add, hd.const_mul, hdYw] at this
    linear_combination this
  -- orders of `U`, `B`: `B_{2ℓ} = (U_{2ℓ})'/2 = 0`
  have hUge : OrdGe ord U (2 * ord Y) := by
    rw [hU]
    exact (ho.ge_div (ho.ge_pow hX.ge_Y 2) hr0).mono (by rw [hX.r_ord]; push_cast; linarith)
  have hUc : coef (2 * ord Y) U = -4 * c := by
    have h := hc.coef_mul_of hUge hX.ge_r (add_zero _)
    rw [hUr, pow_two, hc.coef_mul_of hX.ge_Y hX.ge_Y (two_mul _).symm, ← pow_two, hsq] at h
    have : (coef (2 * ord Y) U + 4 * c) * coef 0 r = 0 := by linear_combination -h
    linear_combination (mul_eq_zero.mp this).resolve_right hρ0
  obtain ⟨hU0, hUo⟩ := hc.ord_eq_of_coef hUge (by rw [hUc]; exact mul_ne_zero (by norm_num) hc0)
  have hBge : OrdGe ord B (2 * ord Y) := by
    rw [hB]
    exact (ho.ge_div (hX.dot.ge U _ hUge) two_ne_zero).mono (by rw [h2o]; linarith)
  have hBc : coef (2 * ord Y) B = 0 := by
    have h := hc.coef_mul_of hBge (hX.ge_ofNat 2) (add_zero _)
    have h4 : δ (-4 * c) = 0 := by
      rw [hδ.mul, hcδ, hδ.neg, hδ.ofNat]
      ring
    rw [show B * 2 = d U by rw [hB]; ring, hX.dot.top U _ hUge, hUc, hc.coef_ofNat, h4] at h
    exact (mul_eq_zero.mp h.symm).resolve_right two_ne_zero
  have hBo : B ≠ 0 → 2 * ord Y < ord B := fun hB0 => by
    rcases lt_or_eq_of_le (hBge.resolve_left hB0) with h | h
    · exact h
    · exfalso
      have := hc.lead B hB0
      rw [← h, hBc] at this
      exact this rfl
  -- the pieces of `A + U/4` and `Ȧ` at an order `s ∈ (2q, 0]` of `B`
  have hr2 : OrdGe ord (r ^ 2) 0 := (ho.ge_pow hX.ge_r 2).mono (by norm_num)
  have hr2c : coef 0 (r ^ 2) = coef 0 r ^ 2 := by
    rw [pow_two, hc.coef_mul_of hX.ge_r hX.ge_r (add_zero 0), pow_two]
  have hwsq : OrdGe ord (w ^ 2) 0 := (ho.ge_pow hX.ge_w 2).mono (by norm_num)
  have hw2 : OrdGe ord (w ^ 2 * (1 + j)⁻¹) 0 := (ho.ge_mul hwsq hinvge).mono (by norm_num)
  have hA4s : ∀ s : ℚ, 2 * ord Y < s → s ≤ 0 → OrdGe ord B s →
      OrdGe ord A4 s ∧ coef s A4 = coef s (w ^ 2 * (1 + j)⁻¹) +
        (coef 0 r * coef s B + coef 0 r ^ 2 * δ (coef s B)) := by
    intro s hs1 hs2 hBs
    have hdB := hX.dot.ge B s hBs
    have hrB : OrdGe ord (r * B) s := (ho.ge_mul hX.ge_r hBs).mono (by linarith)
    have hrdB : OrdGe ord (r ^ 2 * d B) s := (ho.ge_mul hr2 hdB).mono (by linarith)
    have hsum : OrdGe ord (r * B + r ^ 2 * d B) s := ho.ge_add hrB hrdB
    have ht2 : OrdGe ord (j * (r * B + r ^ 2 * d B)) s := (ho.ge_mul hjge hsum).mono (by linarith)
    have ht3 : OrdGe ord (j * r ^ 2 * B ^ 2 / U) (2 * s - 2 * ord Y) := by
      refine (ho.ge_div (ho.ge_mul (ho.ge_mul hjge hr2) (ho.ge_pow hBs 2)) hU0).mono ?_
      rw [hUo]
      push_cast
      linarith
    refine ⟨by rw [hA4e]; exact ho.ge_sub (ho.ge_add (hw2.mono hs2) ht2) (ht3.mono (by linarith)),
      ?_⟩
    rw [hA4e, hc.coef_sub, hc.add, hc.coef_eq_zero_of_ordGe ht3 (by linarith),
      hc.coef_mul_of hjge hsum (zero_add _), hjc, hc.add, hc.coef_mul_of hX.ge_r hBs (zero_add _),
      hc.coef_mul_of hr2 hdB (zero_add _), hr2c, hX.dot.top B s hBs]
    ring
  have hhalf : ∀ (s : ℚ) (f : L), OrdGe ord f s →
      OrdGe ord (f / 2) s ∧ coef s (f / 2) = coef s f / 2 := by
    intro s f hf
    have hge : OrdGe ord (f / 2) s := (ho.ge_div hf two_ne_zero).mono (by rw [h2o]; linarith)
    refine ⟨hge, ?_⟩
    have h := hc.coef_mul_of hge (hX.ge_ofNat 2) (add_zero s)
    rw [div_mul_cancel₀ f two_ne_zero, hc.coef_ofNat] at h
    rw [eq_div_iff two_ne_zero]
    exact h.symm
  have hdAs : ∀ s : ℚ, 2 * ord Y < s → s ≤ 0 → OrdGe ord B s →
      OrdGe ord (d (chartA d I r Y N)) s ∧ coef s (d (chartA d I r Y N)) =
        -(coef s B / 2) + δ (coef s (w ^ 2 * (1 + j)⁻¹) +
          (coef 0 r * coef s B + coef 0 r ^ 2 * δ (coef s B))) := by
    intro s hs1 hs2 hBs
    obtain ⟨hA4ge, hA4c⟩ := hA4s s hs1 hs2 hBs
    obtain ⟨hB2, hB2c⟩ := hhalf s B hBs
    rw [hdA, neg_div]
    refine ⟨ho.ge_add (ho.ge_neg hB2) (hX.dot.ge A4 s hA4ge), ?_⟩
    rw [hc.add, hc.coef_neg, hB2c, hX.dot.top A4 s hA4ge, hA4c]
  -- `ord B ≥ τ = min(0, 1 - n - q)`, else `𝓛 B_s = 0`
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℚ, τ = min 0 (1 - n - ord Y) := ⟨_, rfl⟩
  have hτ0 : τ ≤ 0 := by
    rw [hτdef]
    exact min_le_left _ _
  have hτ2 : 2 * ord Y < τ := by
    rw [hτdef]
    exact lt_min (by linarith) (by linarith)
  have hτ : OrdGe ord B τ := by
    by_cases hB0 : B = 0
    · exact Or.inl hB0
    refine Or.inr (not_lt.mp fun hlt => ?_)
    rw [hτdef] at hlt
    have hs0 : ord B < 0 := lt_of_lt_of_le hlt (min_le_left _ _)
    have hs1 : ord B < 1 - n - ord Y := lt_of_lt_of_le hlt (min_le_right _ _)
    obtain ⟨hge, hcoef⟩ := hdAs (ord B) (hBo hB0) hs0.le (OrdGe.of_eq rfl)
    have h8 := congrArg (coef (ord B + ord Y)) hX.A_eq
    rw [hc.coef_mul_of hge hX.ge_N rfl, hcoef, hX.sign,
      hc.coef_eq_zero_of_ordGe hΦ64 (by linarith), hc.coef_eq_zero_of_ordGe hw2 hs0,
      zero_add] at h8
    have hL0 : δ (coef 0 r * coef (ord B) B + coef 0 r ^ 2 * δ (coef (ord B) B)) -
        coef (ord B) B / 2 = 0 := by
      linear_combination (mul_eq_zero.mp h8).resolve_right (mul_ne_zero hι0 hG0)
    exact hc.lead B hB0 (hδ.eq_zero_of_euler hk hδρ (isAlgebraic_adjoin_I (hX.alg _ B)) hL0)
  -- the terms of the second chart equation
  have hJ'ge : ∀ t : ℚ, 2 * ord Y < t → t ≤ 0 → OrdGe ord B t → OrdGe ord J' t := by
    intro t ht1 ht2 hBt
    obtain ⟨hA4t, -⟩ := hA4s t ht1 ht2 hBt
    have hB2U : OrdGe ord (r ^ 2 * B ^ 2 / U) t :=
      (ho.ge_div (ho.ge_mul hr2 (ho.ge_pow hBt 2)) hU0).mono
        (by rw [hUo]; push_cast; linarith)
    have hrBY : OrdGe ord ((algebraMap ℝ L μ - algebraMap ℝ L σ) * r ^ 2 * B / Y) t :=
      (ho.ge_div (ho.ge_mul (ho.ge_mul (ho.ge_sub (hX.ge_real μ) (hX.ge_real σ)) hr2) hBt)
        hY0).mono (by linarith)
    rw [hJ']
    exact ho.ge_add (ho.ge_sub (ho.ge_add ((hX.ge_real K₀).mono ht2) hA4t) hB2U) hrBY
  have hwi : OrdGe ord w⁻¹ 0 := OrdGe.of_eq (by rw [ho.inv hw0, hX.w_ord, neg_zero])
  have hT1 : ∀ t : ℚ, 2 * ord Y < t → t ≤ 0 → OrdGe ord B t →
      OrdGe ord (d (J' / w) * N) (t + ord Y) := by
    intro t ht1 ht2 hBt
    have hJw : OrdGe ord (J' / w) t :=
      (ho.ge_div (hJ'ge t ht1 ht2 hBt) hw0).mono (by rw [hX.w_ord]; linarith)
    exact ho.ge_mul (hX.dot.ge _ _ hJw) hX.ge_N
  have hw8 : OrdGe ord (w + 8 * r) 0 :=
    ho.ge_add hX.ge_w ((ho.ge_mul (hX.ge_ofNat 8) hX.ge_r).mono (by norm_num))
  have hw8c : coef 0 (w + 8 * r) = coef 0 w + 8 * coef 0 r := by
    rw [hc.add, hc.coef_mul_of (hX.ge_ofNat 8) hX.ge_r (add_zero 0), hc.coef_ofNat]
  have hYw8 : OrdGe ord (Y * (w + 8 * r)) (ord Y) := (ho.ge_mul hX.ge_Y hw8).mono (by linarith)
  have h2r : OrdGe ord (2 * r) 0 := (ho.ge_mul (hX.ge_ofNat 2) hX.ge_r).mono (by norm_num)
  have h2rw : OrdGe ord (2 * r * w ^ 2) 0 := (ho.ge_mul h2r hwsq).mono (by norm_num)
  have h2rwc : coef 0 (2 * r * w ^ 2) = 2 * coef 0 r * coef 0 w ^ 2 := by
    rw [hc.coef_mul_of h2r hwsq (add_zero 0), hc.coef_mul_of (hX.ge_ofNat 2) hX.ge_r (add_zero 0),
      hc.coef_ofNat, hX.coef_w_sq]
  obtain ⟨h2rw0, h2rwo⟩ := hc.ord_eq_of_coef h2rw (by
    rw [h2rwc]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hρ0) (pow_ne_zero 2 hω0))
  have hP1ge : OrdGe ord P1 (ord Y) := by
    rw [hP1]
    exact (ho.ge_div hYw8 h2rw0).mono (by rw [h2rwo]; linarith)
  have hP1c : coef (ord Y) P1 * (2 * coef 0 r * coef 0 w ^ 2) =
      coef (ord Y) Y * (coef 0 w + 8 * coef 0 r) := by
    have h := hc.coef_mul_of hP1ge h2rw (add_zero _)
    rw [show P1 * (2 * r * w ^ 2) = Y * (w + 8 * r) by rw [hP1]; field_simp, h2rwc,
      hc.coef_mul_of hX.ge_Y hw8 (add_zero _), hw8c] at h
    exact h.symm
  have hω8 : coef 0 w + 8 * coef 0 r ≠ 0 := fun h0 => by
    have := congrArg δ h0
    rw [hδ.add, hX.delta_omega, hδ.mul, hδ.ofNat, hδρ, hδ.zero] at this
    norm_num at this
  have hp10 : coef (ord Y) P1 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hP1c
    exact mul_ne_zero hG0 hω8 hP1c.symm
  have hP1N : OrdGe ord (P1 * N) (2 * ord Y) := (ho.ge_mul hP1ge hX.ge_N).mono (by linarith)
  have hP1Nc : coef (2 * ord Y) (P1 * N) = coef (ord Y) P1 * (coef 0 I * coef (ord Y) Y) := by
    rw [hc.coef_mul_of hP1ge hX.ge_N (two_mul _).symm, hX.sign]
  have hP2N : ∀ t : ℚ, OrdGe ord B t → OrdGe ord (P2 * N) t := by
    intro t hBt
    have h := ho.ge_mul (ho.ge_div (ho.ge_mul hX.ge_r hBt) (mul_ne_zero hY0 hw0)) hX.ge_N
    rw [hP2]
    refine h.mono ?_
    rw [ho.mul _ _ hY0 hw0, hX.w_ord]
    linarith
  obtain ⟨he, hec⟩ := hX.e_facts
  have hIe : OrdGe ord (I * e) (-2 * ord Y) := (ho.ge_mul hX.ge_I he).mono (by linarith)
  have hIeA : OrdGe ord (I * e * chartA d I r Y N) 0 := (ho.ge_mul hIe hX.ge_A).mono (by linarith)
  have hIeAN : OrdGe ord (I * e * chartA d I r Y N * N) (ord Y) :=
    (ho.ge_mul hIeA hX.ge_N).mono (by linarith)
  have hIeANc : coef (ord Y) (I * e * chartA d I r Y N * N) =
      2 * (coef 0 I * coef (ord Y) Y) := by
    rw [hc.coef_mul_of hIeA hX.ge_N (zero_add _),
      hc.coef_mul_of hIe hX.ge_A (by ring : -2 * ord Y + 2 * ord Y = 0),
      hc.coef_mul_of hX.ge_I he (zero_add _), hX.coef_A, hA, hX.sign]
    have h1 : coef 0 r * (coef (-2 * ord Y) e * coef 0 I * c * 4 - 8) = 0 := by
      linear_combination coef (-2 * ord Y) e * coef 0 I * hsq - hec
    have hec' : coef (-2 * ord Y) e * coef 0 I * c = 2 := by
      linear_combination (mul_eq_zero.mp h1).resolve_left hρ0 / 4
    linear_combination (coef 0 I * coef (ord Y) Y) * hec'
  have hs' : ∀ (t : ℚ) (f : L), OrdGe ord f t →
      coef t (algebraMap ℝ L ((σ + μ) / 2) * f) = algebraMap ℝ κ ((σ + μ) / 2) * coef t f :=
    fun t f hf => hc.coef_algebraMap_mul hX.real _ hf
  have h64 : ∀ t : ℚ, t ≤ -n → coef t (-64 * W) = -64 * coef t W := by
    intro t ht
    rw [hc.coef_mul_of (ho.ge_neg (hX.ge_ofNat 64)) (hX.W_ge.mono ht) (zero_add t), hc.coef_neg,
      hc.coef_ofNat]
  -- `σ + μ = 0` if `2ℓ > n`, comparing degrees `2ℓ`
  have hσμ_of : 2 * ord Y < -n → σ + μ = 0 := by
    intro hlt
    have hτq : ord Y < τ := by
      rw [hτdef]
      exact lt_min hq0 (by linarith)
    have h := congrArg (coef (2 * ord Y)) hF
    rw [hc.add, hc.add, hc.add, hc.coef_eq_zero_of_ordGe (hT1 τ hτ2 hτ0 hτ) (by linarith),
      hs' _ _ hP1N, hs' _ _ ((hP2N τ hτ).mono hτ2.le),
      hc.coef_eq_zero_of_ordGe (hP2N τ hτ) hτ2, hP1Nc, h64 _ (by linarith),
      hc.coef_eq_zero_of_ordGe hX.W_ge hlt, hc.coef_eq_zero_of_ordGe hIeAN (by linarith)] at h
    have h' : algebraMap ℝ κ ((σ + μ) / 2) *
        (coef (ord Y) P1 * (coef 0 I * coef (ord Y) Y)) = 0 := by
      linear_combination h
    have h0 := (mul_eq_zero.mp h').resolve_right (mul_ne_zero hp10 (mul_ne_zero hι0 hG0))
    rw [map_eq_zero_iff _ (algebraMap ℝ κ).injective] at h0
    linarith
  -- `ℓ ≥ n`: comparing degrees `n`
  have hqn : ord Y ≤ -n := by
    by_contra hlt'
    have hlt : -n < ord Y := not_le.mp hlt'
    have hτn : -n < τ := by
      rw [hτdef]
      exact lt_min (by linarith) (by linarith)
    have hτqn : -n - ord Y < τ := by
      rw [hτdef]
      exact lt_min (by linarith) (by linarith)
    have h := congrArg (coef (-n)) hF
    rw [hc.add, hc.add, hc.add, hc.coef_eq_zero_of_ordGe (hT1 τ hτ2 hτ0 hτ) (by linarith),
      hs' _ _ ((hP2N τ hτ).mono hτn.le), hc.coef_eq_zero_of_ordGe (hP2N τ hτ) hτn,
      h64 _ le_rfl, hX.W_coef, hc.coef_eq_zero_of_ordGe hIeAN hlt] at h
    rcases lt_trichotomy (2 * ord Y) (-n) with h2 | h2 | h2
    · rw [hσμ_of h2, zero_div, map_zero, zero_mul, hc.coef_zero] at h
      exact hab (by linear_combination h / 64)
    · rw [← h2, hs' _ _ hP1N, hP1Nc] at h
      have h' : algebraMap ℝ κ ((σ + μ) / 2) *
          (coef (ord Y) P1 * (coef 0 I * coef (ord Y) Y)) =
          -64 * (algebraMap ℝ κ a + algebraMap ℝ κ b * coef 0 r) := by
        linear_combination h
      have hT : coef 0 r * (-8 * algebraMap ℝ κ ((σ + μ) / 2) * coef 0 I * c *
          (algebraMap ℝ κ E + 1 * coef 0 r) + 64 * (algebraMap ℝ κ a +
            algebraMap ℝ κ b * coef 0 r) * coef 0 w ^ 2) = 0 := by
        linear_combination coef 0 r * coef 0 w ^ 2 * h' -
          (algebraMap ℝ κ ((σ + μ) / 2) * coef 0 I * coef (ord Y) Y / 2) * hP1c -
          (algebraMap ℝ κ ((σ + μ) / 2) * coef 0 I * (coef 0 w + 8 * coef 0 r) / 2) * hsq +
          2 * algebraMap ℝ κ ((σ + μ) / 2) * coef 0 I * c * coef 0 r * hX.coef_w
      have hT' := (mul_eq_zero.mp hT).resolve_left hρ0
      refine hδ.affine_false hδρ (X := -8 * algebraMap ℝ κ ((σ + μ) / 2) * coef 0 I * c)
        (s := algebraMap ℝ κ E) (t := 1) (E := E) (a := a)
        (by simp only [hδ.mul, hδ.neg, hδ.ofNat, hδ.const, hX.delta_iota, hcδ]; ring)
        (hδ.const E) hδ.one hX.b_ne ?_
      rw [← hX.coef_w]
      linear_combination hT'
    · rw [hc.coef_eq_zero_of_ordGe ((ho.ge_mul (hX.ge_real _) hP1N).mono
        (by linarith : 2 * ord Y ≤ 0 + 2 * ord Y)) h2] at h
      exact hab (by linear_combination h / 64)
  have hσμ : σ + μ = 0 := hσμ_of (by linarith)
  have hτz : τ = 0 := by
    rw [hτdef]
    exact min_eq_left (by linarith)
  rw [hτz] at hτ
  -- `𝓛 B₀ = 4w`, so `B₀ = 32E - 32ρ/7`
  have hq2 : 2 * ord Y < 0 := by linarith
  obtain ⟨hdA0, hdA0c⟩ := hdAs 0 hq2 le_rfl hτ
  have hw2c : coef 0 (w ^ 2 * (1 + j)⁻¹) = coef 0 w ^ 2 * (1 / 2) := by
    rw [hc.coef_mul_of hwsq hinvge (add_zero 0), hX.coef_w_sq, hinvc]
  have hL : δ (coef 0 r * coef 0 B + coef 0 r ^ 2 * δ (coef 0 B)) - coef 0 B / 2 =
      16 * (algebraMap ℝ κ E - coef 0 r) := by
    have h8 := congrArg (coef (ord Y)) hX.A_eq
    rw [hc.coef_mul_of hdA0 hX.ge_N (zero_add _), hdA0c, hX.sign,
      hc.coef_eq_zero_of_ordGe hΦ64 (by linarith), hw2c] at h8
    have h0 := (mul_eq_zero.mp h8).resolve_right (mul_ne_zero hι0 hG0)
    rw [hδ.add, hδ.mul, hδ.sq, hX.delta_omega, hδ.div_ofNat, hδ.one, hX.coef_w] at h0
    linear_combination h0
  have hB0e : coef 0 B = 32 * algebraMap ℝ κ E - 32 * coef 0 r / 7 :=
    hδ.euler_linear hk hδρ (IntermediateField.algebraMap_mem _ E)
      (isAlgebraic_adjoin_I (hX.alg 0 B)) hL
  have hδB0 : δ (coef 0 B) = -32 / 7 := by
    rw [hB0e, hδ.sub, hδ.div_ofNat, hδ.mul, hδ.mul, hδ.ofNat 32, hδ.const, hδρ]
    ring
  -- `J₀ = K + w²/2 + 32Er - 64r²/7` and the second chart equation in degree `ℓ`
  obtain ⟨hA40, hA40c⟩ := hA4s 0 hq2 le_rfl hτ
  have hJ'0 := hJ'ge 0 hq2 le_rfl hτ
  have hJ'c : coef 0 J' = algebraMap ℝ κ (K₀ + 8 * E ^ 2) + algebraMap ℝ κ (16 * E) * coef 0 r +
      algebraMap ℝ κ (-8 / 7) * coef 0 r ^ 2 := by
    have hB2U : OrdGe ord (r ^ 2 * B ^ 2 / U) (-2 * ord Y) :=
      (ho.ge_div (ho.ge_mul hr2 (ho.ge_pow hτ 2)) hU0).mono (by rw [hUo]; push_cast; linarith)
    have hrBY : OrdGe ord ((algebraMap ℝ L μ - algebraMap ℝ L σ) * r ^ 2 * B / Y) (-ord Y) :=
      (ho.ge_div (ho.ge_mul (ho.ge_mul (ho.ge_sub (hX.ge_real μ) (hX.ge_real σ)) hr2) hτ)
        hY0).mono (by linarith)
    rw [hJ', hc.add, hc.coef_sub, hc.add, hc.const, hA40c, hw2c,
      hc.coef_eq_zero_of_ordGe hB2U (by linarith), hc.coef_eq_zero_of_ordGe hrBY (by linarith),
      hδB0, hB0e, hX.coef_w]
    simp only [map_add, map_mul, map_pow, map_div₀, map_neg, map_ofNat]
    ring
  have hδJ0 : δ (coef 0 J') = algebraMap ℝ κ (16 * E) +
      2 * algebraMap ℝ κ (-8 / 7) * coef 0 r := by
    rw [hJ'c]
    simp only [hδ.add, hδ.mul, hδ.sq, hδ.const, hδρ]
    ring
  have hJw0 : OrdGe ord (J' / w) 0 := (ho.ge_div hJ'0 hw0).mono (by rw [hX.w_ord]; linarith)
  have hJwc : coef 0 (J' / w) = coef 0 J' * (coef 0 w)⁻¹ := by
    rw [div_eq_mul_inv, hc.coef_mul_of hJ'0 hwi (add_zero 0), hX.coef_w_inv]
  have h := congrArg (coef (ord Y)) hF
  rw [hσμ, zero_div, map_zero, zero_mul, zero_mul, add_zero, add_zero, hc.add,
    hc.coef_mul_of (hX.dot.ge _ _ hJw0) hX.ge_N (zero_add _), hX.dot.top _ _ hJw0, hJwc,
    hX.sign, hIeANc, h64 _ hqn, hδ.mul, hδ.inv hω0, hX.delta_omega, hδJ0] at h
  -- `P ι G = -64 W_ℓ ω²` with `P = δJ₀ ω + 4 J₀ - 2 ω²`, of degree two in `ρ`
  have hωi := mul_inv_cancel₀ hω0
  have hP : (algebraMap ℝ κ (-192 / 7) * coef 0 r ^ 2 + algebraMap ℝ κ (384 * E / 7) * coef 0 r +
      algebraMap ℝ κ (64 * E ^ 2 + 4 * K₀)) * (coef 0 I * coef (ord Y) Y) =
      -64 * coef (ord Y) W * (4 * (algebraMap ℝ κ E - coef 0 r)) ^ 2 := by
    have h' : ((algebraMap ℝ κ (16 * E) + 2 * algebraMap ℝ κ (-8 / 7) * coef 0 r) * coef 0 w +
        4 * coef 0 J' - 2 * coef 0 w ^ 2) * (coef 0 I * coef (ord Y) Y) =
        -64 * coef (ord Y) W * coef 0 w ^ 2 := by
      linear_combination coef 0 w ^ 2 * h -
        ((algebraMap ℝ κ (16 * E) + 2 * algebraMap ℝ κ (-8 / 7) * coef 0 r) * coef 0 w *
          coef 0 I * coef (ord Y) Y + 4 * coef 0 J' * coef 0 I * coef (ord Y) Y *
            (coef 0 w * (coef 0 w)⁻¹ + 1)) * hωi
    rw [hJ'c, hX.coef_w] at h'
    simp only [map_add, map_mul, map_pow, map_div₀, map_neg, map_ofNat] at h' ⊢
    linear_combination h'
  have hPv0 : algebraMap ℝ κ (-192 / 7) * coef 0 r ^ 2 + algebraMap ℝ κ (384 * E / 7) * coef 0 r +
      algebraMap ℝ κ (64 * E ^ 2 + 4 * K₀) ≠ 0 := fun h0 => by
    have := hδ.cubic_lead_eq_zero hδρ (c3 := algebraMap ℝ κ (-192 / 7))
      (c2 := algebraMap ℝ κ (384 * E / 7)) (c1 := algebraMap ℝ κ (64 * E ^ 2 + 4 * K₀)) (c0 := 0)
      (hδ.const _) (hδ.const _) (hδ.const _) hδ.zero (by linear_combination coef 0 r * h0)
    rw [map_eq_zero_iff _ (algebraMap ℝ κ).injective] at this
    norm_num at this
  rcases lt_or_eq_of_le hqn with hlt | heq
  · -- `ℓ > n`: `P = 0`, impossible in degree two
    rw [hc.coef_eq_zero_of_ordGe hX.W_ge hlt, mul_zero, zero_mul] at hP
    exact hPv0 ((mul_eq_zero.mp hP).resolve_right (mul_ne_zero hι0 hG0))
  · -- `ℓ = n`: `G = -64 W_n ω²/(ι P)` is rational in `ρ` over `ℂ(c)`, against `G² = -4cρ`
    have hWq : coef (ord Y) W = algebraMap ℝ κ a + algebraMap ℝ κ b * coef 0 r := by
      rw [heq]
      exact hX.W_coef
    rw [hWq] at hP
    set k' := IntermediateField.adjoin ℝ ({coef 0 I, c} : Set κ) with hk'_def
    set M := IntermediateField.adjoin k' ({coef 0 r} : Set κ) with hM_def
    have hk' : ∀ x ∈ k', δ x = 0 := fun x hx => hδ.eq_zero_of_mem_adjoin (fun s hs => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with h1 | h1 <;> rw [h1]
      exacts [hX.delta_iota, hcδ]) hx
    have hkM : ∀ x ∈ k', x ∈ M := fun x hx => by
      simpa using IntermediateField.algebraMap_mem M (⟨x, hx⟩ : k')
    have hρM : coef 0 r ∈ M := IntermediateField.mem_adjoin_simple_self k' _
    have hιk : coef 0 I ∈ k' := IntermediateField.subset_adjoin ℝ _ (by simp)
    have hck : c ∈ k' := IntermediateField.subset_adjoin ℝ _ (by simp)
    have hRM : ∀ x : ℝ, algebraMap ℝ κ x ∈ M := fun x =>
      hkM _ (IntermediateField.algebraMap_mem k' x)
    have hPM : algebraMap ℝ κ (-192 / 7) * coef 0 r ^ 2 + algebraMap ℝ κ (384 * E / 7) * coef 0 r +
        algebraMap ℝ κ (64 * E ^ 2 + 4 * K₀) ∈ M :=
      add_mem (add_mem (mul_mem (hRM _) (pow_mem hρM 2)) (mul_mem (hRM _) hρM)) (hRM _)
    have hGe : coef (ord Y) Y = -64 * (algebraMap ℝ κ a + algebraMap ℝ κ b * coef 0 r) *
        (4 * (algebraMap ℝ κ E - coef 0 r)) ^ 2 /
        (coef 0 I * (algebraMap ℝ κ (-192 / 7) * coef 0 r ^ 2 +
          algebraMap ℝ κ (384 * E / 7) * coef 0 r + algebraMap ℝ κ (64 * E ^ 2 + 4 * K₀))) := by
      rw [eq_div_iff (mul_ne_zero hι0 hPv0)]
      linear_combination hP
    have hGM : coef (ord Y) Y ∈ M := by
      rw [hGe]
      exact div_mem (mul_mem (mul_mem (neg_mem (ofNat_mem M 64))
        (add_mem (hRM a) (mul_mem (hRM b) hρM)))
        (pow_mem (mul_mem (ofNat_mem M 4) (sub_mem (hRM E) hρM)) 2)) (mul_mem (hkM _ hιk) hPM)
    exact hδ.sq_ne_mul_of_mem_adjoin hk' hδρ hGM (mul_mem (neg_mem (ofNat_mem k' 4)) hck)
      (mul_ne_zero (by norm_num) hc0) hsq

end IsChart

end QS.PeriodicMoment
