module

public import QS.Proofs.MeridianLabelPlanar
public import QS.Proofs.MeridianLabelSeries
public import QS.Proofs.MeridianLabelBound
public import QS.Proofs.MeridianLabelCalculus
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Existence of the meridian label: convergence and evaluation of the formal label.

The formal label `coef` of `MeridianLabelSeries` solves the planar label equation for `Ψ = v²`
coefficientwise in `ζ^a ζ̄^b`, `ζ = x + i y` (`resid_coef`), is symmetric (`coef_symm`) and is
normalized, `v = ζ ζ̄ + O₃ = x² + y² + O₃` (`coef_low`). The two analytic steps are separate
lemmas:

* **Convergence** (`coef_bound`): `|coef a b| ≤ K M^(a+b)`. The proof in `MeridianLabelBound`
  uses a Catalan majorant.
* **Evaluation** (`isPlanarLabel_of_formal`): a symmetric real coefficient array with a
  geometric bound that solves the recurrence coefficientwise and has the normalization gives a
  smooth planar label `v = Re Σ c a b ζ^a ζ̄^b` on a small ball. This is termwise
  differentiation and multiplication of absolutely convergent double power series
  (`MeridianLabelCalculus`).

`exists_planarLabel` combines them, and `exists_meridian` transports the planar label to the
meridian coordinates `(t, z) = (R², z)` by `IsPlanarLabel.meridian`. -/

public section

namespace QS.MeridianLabel

open scoped ContDiff

/-- A real array as a complex array. -/
def cR (c : ℕ → ℕ → ℝ) (a b : ℕ) : ℂ := (c a b : ℂ)

/-- The real function of a real coefficient array in the basis `ζ^a ζ̄^b`: `Re Σ c a b ζ^a ζ̄^b`. -/
noncomputable def evalSeries (c : ℕ → ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (ser (cR c) p).re

/-- The radius of the ball on which the series is evaluated. -/
noncomputable def evalRadius (M : ℝ) : ℝ := 1 / (4 * max M 1)

/-- **Convergence of the formal label** by the majorant in `MeridianLabelBound`. -/
theorem coef_bound : ∃ K M : ℝ, 0 < M ∧ ∀ a b : ℕ, |coef a b| ≤ K * M ^ (a + b) :=
  ⟨1 + bA, 4 * bB, by have := bB_pos; positivity, coef_bound'⟩

/-! ### Evaluation -/

theorem isGeo_of_bound {c : ℕ → ℕ → ℝ} {K M : ℝ} (hM : 0 < M)
    (hb : ∀ a b : ℕ, |c a b| ≤ K * M ^ (a + b)) : IsGeo (max M 1) (cR c) := by
  have hK : 0 ≤ K := by have := (abs_nonneg _).trans (hb 0 0); simpa using this
  refine ⟨K, 0, fun a b => ?_⟩
  rw [cR, Complex.norm_real, Real.norm_eq_abs]
  have h := pow_le_pow_left₀ hM.le (le_max_left M 1) (a + b)
  calc |c a b| ≤ K * M ^ (a + b) := hb a b
    _ ≤ K * max M 1 ^ (a + b) := mul_le_mul_of_nonneg_left h hK
    _ = _ := by rw [pow_add]; ring

theorem conv_evalRadius (M : ℝ) : Conv (max M 1) (evalRadius M) := by
  have h1 : (1 : ℝ) ≤ max M 1 := le_max_right M 1
  have h0 : (0 : ℝ) < max M 1 := lt_of_lt_of_le one_pos h1
  have h0' : max M 1 ≠ 0 := h0.ne'
  refine ⟨h1, div_pos one_pos (mul_pos four_pos h0), ?_⟩
  have : 2 * evalRadius M * max M 1 = 1 / 2 := by
    unfold evalRadius
    field_simp
    ring
  rw [this]
  norm_num

theorem shC_cR (c : ℕ → ℕ → ℝ) (α β a b : ℕ) : shC (cR c) α β a b = (sh c α β a b : ℂ) := by
  unfold shC sh cR
  split_ifs <;> simp

theorem cmulC_cR (c : ℕ → ℕ → ℝ) (a b : ℕ) : cmulC (cR c) (cR c) a b = (cmul c c a b : ℂ) := by
  simp [cmulC, cmul, cR]

theorem shC_Q10 (P : ℕ → ℕ → ℂ) (a b : ℕ) :
    shC (fun a b => 4 * dx (dy P) a b) 1 0 a b = 4 * (a : ℂ) * ((b : ℂ) + 1) * P a (b + 1) := by
  unfold shC dx dy
  rcases a with _ | a
  · simp
  · rw [if_pos ⟨by omega, by omega⟩]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    push_cast
    ring

theorem shC_Q01 (P : ℕ → ℕ → ℂ) (a b : ℕ) :
    shC (fun a b => 4 * dx (dy P) a b) 0 1 a b = 4 * ((a : ℂ) + 1) * (b : ℂ) * P (a + 1) b := by
  unfold shC dx dy
  rcases b with _ | b
  · simp
  · rw [if_pos ⟨by omega, by omega⟩]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    push_cast
    ring

/-- The coefficient array of `(1 + x) Δ Ψ - ∂ₓ Ψ - 16 (1 + x)³ v` for `v = Σ C ζ^a ζ̄^b`,
`Ψ = Σ P ζ^a ζ̄^b`, written with `Δ = 4 ∂∂̄`, `x = (ζ + ζ̄)/2`, `∂ₓ = ∂ + ∂̄`. -/
noncomputable def Zarr (C P : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  4 * dx (dy P) a b + 1 / 2 * shC (fun a b => 4 * dx (dy P) a b) 1 0 a b +
    1 / 2 * shC (fun a b => 4 * dx (dy P) a b) 0 1 a b - dx P a b - dy P a b -
    (16 * C a b + 24 * (shC C 1 0 a b + shC C 0 1 a b) + 12 * (shC C 2 0 a b + shC C 0 2 a b) +
      24 * shC C 1 1 a b + 2 * (shC C 3 0 a b + shC C 0 3 a b) +
      6 * (shC C 2 1 a b + shC C 1 2 a b))

/-- `resid` is the coefficient array of the PDE residual. -/
theorem resid_eq_Zarr (c : ℕ → ℕ → ℝ) (a b : ℕ) :
    (resid c a b : ℂ) = Zarr (cR c) (cmulC (cR c) (cR c)) a b := by
  unfold Zarr
  rw [shC_Q10, shC_Q01]
  simp only [shC_cR, dx, dy, cmulC_cR, cR, resid, op, src, srcLow]
  push_cast
  ring

/-- **The series identity**: if the coefficient array of the residual vanishes, so does the
residual, `(1 + x) (Δ Ψ) - ∂ₓ Ψ = 16 (1 + x)³ v`, with `Δ Ψ`, `∂ₓ Ψ` the termwise series. -/
theorem series_identity {R r : ℝ} (h : Conv R r) {C P : ℕ → ℕ → ℂ} (hC : IsGeo R C)
    (hP : IsGeo R P) (hZ : ∀ a b, Zarr C P a b = 0) {p : ℝ × ℝ}
    (hp : p ∈ Metric.ball (0 : ℝ × ℝ) r) :
    ((1 + p.1 : ℝ) : ℂ) * (ser (dser (1, 0) (dser (1, 0) P)) p +
      ser (dser (0, 1) (dser (0, 1) P)) p) - ser (dser (1, 0) P) p =
      ((16 * (1 + p.1) ^ 3 : ℝ) : ℂ) * ser C p := by
  have hR1 := h.one_le
  have hQ : IsGeo R (fun a b => 4 * dx (dy P) a b) := ((hP.dy hR1).dx hR1).smul 4
  have F1 : ser (dser (1, 0) (dser (1, 0) P)) p + ser (dser (0, 1) (dser (0, 1) P)) p =
      ser (fun a b => 4 * dx (dy P) a b) p := by
    refine ((hasSum_ser h ((hP.dser hR1 _).dser hR1 _) hp).add
      (hasSum_ser h ((hP.dser hR1 _).dser hR1 _) hp)).unique
      ((hasSum_ser h hQ hp).congr_fun fun ab => ?_)
    simp only [dser, dx, dy, zl_apply, zbl_apply]
    push_cast
    linear_combination mon ab.1 ab.2 p *
      ((((ab.1 : ℂ) + 1) * ((ab.1 : ℂ) + 1 + 1) * P (ab.1 + 1 + 1) ab.2 +
        ((ab.2 : ℂ) + 1) * ((ab.2 : ℂ) + 1 + 1) * P ab.1 (ab.2 + 1 + 1)) -
        2 * (((ab.1 : ℂ) + 1) * ((ab.2 : ℂ) + 1) * P (ab.1 + 1) (ab.2 + 1))) * Complex.I_sq
  have F2 : ser (dser (1, 0) P) p = ser (dx P) p + ser (dy P) p := by
    refine (hasSum_ser h (hP.dser hR1 _) hp).unique
      (((hasSum_ser h (hP.dx hR1) hp).add (hasSum_ser h (hP.dy hR1) hp)).congr_fun fun ab => ?_)
    simp only [dser, zl_apply, zbl_apply]
    push_cast
    ring
  have sQ := hasSum_ser h hQ hp
  have sQ10 := hasSum_shC h hQ hp 1 0
  have sQ01 := hasSum_shC h hQ hp 0 1
  have sdx := hasSum_ser h (hP.dx hR1) hp
  have sdy := hasSum_ser h (hP.dy hR1) hp
  have sC := hasSum_ser h hC hp
  have s10 := hasSum_shC h hC hp 1 0
  have s01 := hasSum_shC h hC hp 0 1
  have s20 := hasSum_shC h hC hp 2 0
  have s02 := hasSum_shC h hC hp 0 2
  have s11 := hasSum_shC h hC hp 1 1
  have s30 := hasSum_shC h hC hp 3 0
  have s03 := hasSum_shC h hC hp 0 3
  have s21 := hasSum_shC h hC hp 2 1
  have s12 := hasSum_shC h hC hp 1 2
  have hall := ((sQ.add ((sQ10.mul_left (1 / 2)).add (sQ01.mul_left (1 / 2)))).sub
    (sdx.add sdy)).sub ((sC.mul_left 16).add (((s10.add s01).mul_left 24).add
      (((s20.add s02).mul_left 12).add ((s11.mul_left 24).add
        (((s30.add s03).mul_left 2).add ((s21.add s12).mul_left 6))))))
  have F3 := hall.unique (hasSum_zero.congr_fun fun ab => by
    have hz := hZ ab.1 ab.2
    unfold Zarr at hz
    beta_reduce
    linear_combination mon ab.1 ab.2 p * hz)
  simp only [mon] at F3
  have hx : ((p.1 : ℝ) : ℂ) = (zl p + zbl p) / 2 := by
    rw [zl_apply, zbl_apply]
    ring
  push_cast
  rw [hx]
  linear_combination (1 + (zl p + zbl p) / 2) * F1 - F2 + F3

theorem pde_of_formal {c : ℕ → ℕ → ℝ} (hres : ∀ a b, resid c a b = 0) (hsym : IsSymm c)
    {R r : ℝ} (h : Conv R r) (hC : IsGeo R (cR c)) {p : ℝ × ℝ}
    (hp : p ∈ Metric.ball (0 : ℝ × ℝ) r) :
    (1 + p.1) * (fderiv ℝ (fderiv ℝ fun q => evalSeries c q ^ 2) p (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ fun q => evalSeries c q ^ 2) p (0, 1) (0, 1)) -
      fderiv ℝ (fun q => evalSeries c q ^ 2) p (1, 0) = 16 * (1 + p.1) ^ 3 * evalSeries c p := by
  have hR1 := h.one_le
  have hP : IsGeo R (cmulC (cR c) (cR c)) := hC.cmulC hR1 hC
  have him : ∀ q, (ser (cR c) q).im = 0 := fun q => im_ser_real hsym q
  have hsq : Set.EqOn (fun q => evalSeries c q ^ 2)
      (fun q => (ser (cmulC (cR c) (cR c)) q).re) (Metric.ball 0 r) := by
    intro q hq
    simp only [evalSeries]
    rw [← ser_mul h hC hC hq, Complex.mul_re, him q]
    ring
  obtain ⟨e1, e2⟩ := fderiv_eq_of_eqOn Metric.isOpen_ball hsq hp
  rw [e2, e1, fderiv2_re_ser h hP hp, fderiv2_re_ser h hP hp, fderiv_re_ser h hP hp]
  have hZ : ∀ a b, Zarr (cR c) (cmulC (cR c) (cR c)) a b = 0 := fun a b => by
    rw [← resid_eq_Zarr, hres a b, Complex.ofReal_zero]
  have key := congrArg Complex.re (series_identity h hC hP hZ hp)
  rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re] at key
  exact key

/-- **Evaluation of a convergent formal label.** A symmetric real array `c` with
`|c a b| ≤ K M^(a+b)` solving the planar label equation for `Ψ = v²` coefficientwise, with
`c = ζ ζ̄ + O₃`, gives the planar label `v = Re Σ c a b ζ^a ζ̄^b` on the ball of radius
`1 / (4 max M 1)` about the core. On that ball `|ζ| ≤ 2 ‖p‖ < 1/(2 max M 1)`, so the series
and its termwise derivatives converge absolutely (`MeridianLabelCalculus`); `v` is real since
`c` is symmetric (`im_ser_real`), `v² = Re Σ (cmul c c) ζ^a ζ̄^b` (Cauchy product, `ser_mul`),
and `(1 + x) Δ(v²) - ∂ₓ(v²) - 16 (1 + x)³ v = Re Σ resid c a b ζ^a ζ̄^b = 0`
(`series_identity`), by `x = (ζ + ζ̄)/2`, `Δ = 4 ∂∂̄`, `∂ₓ = ∂ + ∂̄`. -/
theorem isPlanarLabel_of_formal {c : ℕ → ℕ → ℝ} (hres : ∀ a b, resid c a b = 0)
    (hsym : IsSymm c)
    (hlow : c 0 0 = 0 ∧ c 1 0 = 0 ∧ c 0 1 = 0 ∧ c 2 0 = 0 ∧ c 1 1 = 1 ∧ c 0 2 = 0)
    {K M : ℝ} (hM : 0 < M) (hb : ∀ a b : ℕ, |c a b| ≤ K * M ^ (a + b)) :
    IsPlanarLabel (Metric.ball 0 (evalRadius M)) (evalSeries c) := by
  have h := conv_evalRadius M
  have hC := isGeo_of_bound hM hb
  obtain ⟨h00, h10, h01, h20, h11, h02⟩ := hlow
  have h0 : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) (evalRadius M) := Metric.mem_ball_self h.pos
  have hv : evalSeries c = fun q => (ser (cR c) q).re := rfl
  have hz : ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) := rfl
  refine ⟨Metric.isOpen_ball, h0, ?_, contDiffOn_re_ser h hC,
    fun p hp => pde_of_formal hres hsym h hC hp, ?_, ?_, ?_⟩
  · intro q hq
    have hq' : ‖q‖ < evalRadius M := by simpa using hq
    have hr : evalRadius M ≤ 1 := by
      unfold evalRadius
      rw [div_le_one (mul_pos four_pos (lt_of_lt_of_le one_pos (le_max_right M 1)))]
      linarith [le_max_right M 1]
    have h1 := norm_fst_le q
    rw [Real.norm_eq_abs] at h1
    linarith [neg_abs_le q.1]
  · show (ser (cR c) ((0 : ℝ), (0 : ℝ))).re = 0
    rw [hz, ser_zero]
    simp [cR, h00]
  · refine ContinuousLinearMap.ext fun u => ?_
    rw [hv, hz, fderiv_re_ser h hC h0 u, ser_zero]
    simp [dser, dx, dy, cR, h10, h01]
  · intro a b
    rw [hv, hz, fderiv2_re_ser h hC h0 a b, ser_zero]
    simp [dser, dx, dy, cR, h20, h11, h02, zl_apply, zbl_apply, Complex.mul_re]
    ring

/-- **The planar label exists** for `Ψ = v²`. -/
theorem exists_planarLabel : ∃ (U : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ), IsPlanarLabel U v := by
  obtain ⟨K, M, hM, hb⟩ := coef_bound
  exact ⟨_, _, isPlanarLabel_of_formal resid_coef coef_symm coef_low hM hb⟩

/-- **The meridian label exists**: every field of `QS.ZeroMomentExample.IsMeridianLabel`, for
`f (t, z) = v (√t - 1, z)`. -/
theorem exists_meridian : ∃ (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ),
    IsOpen D ∧ ((1 : ℝ), (0 : ℝ)) ∈ D ∧ (∀ p ∈ D, 0 < p.1) ∧ ContDiffOn ℝ ∞ f D ∧
    (∀ p ∈ D, 4 * p.1 * fderiv ℝ (fderiv ℝ fun r => f r ^ 2) p (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ fun r => f r ^ 2) p (0, 1) (0, 1) = 16 * p.1 * f p) ∧
    f (1, 0) = 0 ∧ fderiv ℝ f (1, 0) = 0 ∧
    (∀ a b : ℝ × ℝ, fderiv ℝ (fderiv ℝ f) (1, 0) a b = a.1 * b.1 / 2 + 2 * (a.2 * b.2)) := by
  obtain ⟨U, v, h⟩ := exists_planarLabel
  exact ⟨_, _, h.meridian⟩

end QS.MeridianLabel
