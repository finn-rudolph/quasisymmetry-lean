module

public import QS.Lib.MomentFieldOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The order argument at `m = ∞`

Pure valuation lemmas: `ord` is the order of a `ℚ`-valued valuation (`IsOrder`), and the
elements are arbitrary. With `D_* = r h + δ`, `M = r x h² + A₁ h + A₀`, `L = M - R` and

* `D_* u = L` (`u` stands for `h'`),
* `r² u² + r² y h³ = Ψ`, `Ψ = q₂h² + q₁h + q₀ + (s₁h + s₀)u - r R' - D_* Φ`,
* the chain rule `u = a_w ∂_s h + (e₀ h + c₀) ∂_t h + a_m ∂_z h`,

where `r, x, y, δ, A_i, q_i, s_i, a_w, a_m, e₀, c₀` have order `≥ 0` (`r, y, e₀` exactly `0`),
`ord R = -n` with `1 ≤ n ≤ 3`, `R' ≥ -n`, `Φ ≥ 1 - n`, and the partials do not lower orders
(`∂_z` raises by one), there is a contradiction (`false_of_mixedOrder`). We compare orders of the
terms in these identities.

* `false_of_bounded`: `ord h ≥ 0` forces `ord L ≥ 0`, but `ord L = -n`;
* `tie_of_unbounded`: if `ord h = -b < 0`, the two sides of the second identity have different
  orders unless `5b = 2n` (the case `deg h = 2n/5`);
* `false_of_tie`: if `5b = 2n`, then `N = y r² h⁵ + R²` has order `> -2n` (leading terms of
  the elimination polynomial cancel), so `∂_t N` does too; `∂_t r = ∂_t R = 0` and `∂_t y ≠ 0`
  give `ord ∂_t h = -b` (the relation `VB/B = -x/(5y)`), hence `ord h' = -2b` by the chain
  rule, against `ord h' = b - n`.
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

variable {K : Type*} [Field K] {ord : K → ℚ}

/-- The order bound for the right side `Ψ` of `eqStar`. -/
theorem ordGe_psiShape (ho : IsOrder ord) {r δ RD Φ q2 q1 q0 s1 s0 h u : K} {n b qu Q : ℚ}
    (hb : 0 ≤ b) (hq2 : OrdGe ord q2 0) (hq1 : OrdGe ord q1 0) (hq0 : OrdGe ord q0 0)
    (hs1 : OrdGe ord s1 0) (hs0 : OrdGe ord s0 0) (hr : OrdGe ord r 0) (hδ : OrdGe ord δ 0)
    (hRD : OrdGe ord RD (-n)) (hΦ : OrdGe ord Φ (1 - n)) (hh : OrdGe ord h (-b))
    (hu : OrdGe ord u qu) (hQ1 : Q ≤ -2 * b) (hQ2 : Q ≤ -b + qu) (hQ3 : Q ≤ -n)
    (hQ4 : Q ≤ 1 - n - b) :
    OrdGe ord (q2 * h ^ 2 + q1 * h + q0 + (s1 * h + s0) * u - r * RD - (r * h + δ) * Φ) Q := by
  have hh2 : OrdGe ord (h ^ 2) (-2 * b) := (ho.ge_pow hh 2).mono (by push_cast; linarith)
  have hS : OrdGe ord (s1 * h + s0) (-b) :=
    ho.ge_add ((ho.ge_mul hs1 hh).mono (by linarith)) (hs0.mono (by linarith))
  have hD : OrdGe ord (r * h + δ) (-b) :=
    ho.ge_add ((ho.ge_mul hr hh).mono (by linarith)) (hδ.mono (by linarith))
  refine ho.ge_sub (ho.ge_sub (ho.ge_add (ho.ge_add (ho.ge_add ((ho.ge_mul hq2 hh2).mono ?_)
    ((ho.ge_mul hq1 hh).mono ?_)) (hq0.mono ?_)) ((ho.ge_mul hS hu).mono ?_))
    ((ho.ge_mul hr hRD).mono ?_)) ((ho.ge_mul hD hΦ).mono ?_) <;> linarith

/-- Bounded `h`: `ord h ≥ 0` and `ord h' ≥ 0` contradict `D_* u = L`, whose right side has
order `-n < 0`. -/
theorem false_of_bounded (ho : IsOrder ord) {r x δ A₁ A₀ R h u : K} {n : ℚ} (hn : 0 < n)
    (hr : OrdGe ord r 0) (hx : OrdGe ord x 0) (hδ : OrdGe ord δ 0) (hA₁ : OrdGe ord A₁ 0)
    (hA₀ : OrdGe ord A₀ 0) (hR : R ≠ 0) (hRo : ord R = -n) (hh : OrdGe ord h 0)
    (hu : OrdGe ord u 0) (h4 : (r * h + δ) * u = r * x * h ^ 2 + A₁ * h + A₀ - R) : False := by
  have hh2 : OrdGe ord (h ^ 2) 0 := (ho.ge_pow hh 2).mono (by simp)
  have hM : OrdGe ord (r * x * h ^ 2 + A₁ * h + A₀) 0 :=
    ho.ge_add (ho.ge_add ((ho.ge_mul (ho.ge_mul hr hx) hh2).mono (by simp))
      ((ho.ge_mul hA₁ hh).mono (by simp))) hA₀
  have hL := ho.add_exact (neg_ne_zero.mpr hR) (by rw [ho.neg hR, hRo]) hM (by linarith : -n < 0)
  have hlhs : OrdGe ord ((r * h + δ) * u) 0 :=
    (ho.ge_mul (ho.ge_add ((ho.ge_mul hr hh).mono (by simp)) hδ) hu).mono (by simp)
  rw [h4, show r * x * h ^ 2 + A₁ * h + A₀ - R = -R + (r * x * h ^ 2 + A₁ * h + A₀) by ring]
    at hlhs
  exact hlhs.false_of_exact hL.1 hL.2 (by linarith)

/-- Unbounded `h` of order `-b`: the two sides of `eqStar` have different orders unless
`5b = 2n`. -/
theorem tie_of_unbounded (ho : IsOrder ord) {r x y δ A₁ A₀ R RD Φ q2 q1 q0 s1 s0 h u : K}
    {n b : ℚ} (hn3 : n ≤ 3) (hr : r ≠ 0) (hro : ord r = 0) (hx : OrdGe ord x 0) (hy : y ≠ 0)
    (hyo : ord y = 0) (hδ : OrdGe ord δ 0) (hA₁ : OrdGe ord A₁ 0) (hA₀ : OrdGe ord A₀ 0)
    (hR : R ≠ 0) (hRo : ord R = -n) (hRD : OrdGe ord RD (-n)) (hΦ : OrdGe ord Φ (1 - n))
    (hq2 : OrdGe ord q2 0) (hq1 : OrdGe ord q1 0) (hq0 : OrdGe ord q0 0) (hs1 : OrdGe ord s1 0)
    (hs0 : OrdGe ord s0 0) (hh : h ≠ 0) (hho : ord h = -b) (hb : 0 < b)
    (h4 : (r * h + δ) * u = r * x * h ^ 2 + A₁ * h + A₀ - R)
    (hstar : r ^ 2 * u ^ 2 + r ^ 2 * y * h ^ 3 =
      q2 * h ^ 2 + q1 * h + q0 + (s1 * h + s0) * u - r * RD - (r * h + δ) * Φ) :
    5 * b = 2 * n := by
  have hrge : OrdGe ord r 0 := OrdGe.of_eq hro
  have hhge : OrdGe ord h (-b) := OrdGe.of_eq hho
  have hrho : ord (r * h) = -b := by rw [ho.mul _ _ hr hh, hro, hho, zero_add]
  obtain ⟨hD0, hDo⟩ := ho.add_exact (mul_ne_zero hr hh) hrho hδ (by linarith : -b < 0)
  have hM : OrdGe ord (r * x * h ^ 2 + A₁ * h + A₀) (-2 * b) :=
    ho.ge_add (ho.ge_add ((ho.ge_mul (ho.ge_mul hrge hx) (ho.ge_pow hhge 2)).mono
      (by push_cast; linarith)) ((ho.ge_mul hA₁ hhge).mono (by linarith))) (hA₀.mono (by linarith))
  have hu : u = (r * x * h ^ 2 + A₁ * h + A₀ - R) / (r * h + δ) := by
    rw [← h4]
    field_simp
  have hT : r ^ 2 * y * h ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr) hy) (pow_ne_zero 3 hh)
  have hTo : ord (r ^ 2 * y * h ^ 3) = -3 * b := by
    rw [ho.mul _ _ (mul_ne_zero (pow_ne_zero 2 hr) hy) (pow_ne_zero 3 hh),
      ho.mul _ _ (pow_ne_zero 2 hr) hy, ho.pow hr, ho.pow hh, hro, hyo, hho]
    push_cast
    ring
  have e : r ^ 2 * y * h ^ 3 + r ^ 2 * u ^ 2 =
      q2 * h ^ 2 + q1 * h + q0 + (s1 * h + s0) * u - r * RD - (r * h + δ) * Φ := by
    rw [add_comm]
    exact hstar
  by_contra htie
  rcases le_or_gt n (2 * b) with h2b | h2b
  · have hL : OrdGe ord (r * x * h ^ 2 + A₁ * h + A₀ - R) (-2 * b) :=
      ho.ge_sub hM ((OrdGe.of_eq hRo).mono (by linarith))
    have hu' : OrdGe ord u (-b) := by
      rw [hu]
      exact (ho.ge_div hL hD0).mono (by rw [hDo]; linarith)
    have hU : OrdGe ord (r ^ 2 * u ^ 2) (-2 * b) :=
      (ho.ge_mul (ho.ge_pow hrge 2) (ho.ge_pow hu' 2)).mono (by push_cast; linarith)
    obtain ⟨hS0, hSo⟩ := ho.add_exact hT hTo hU (by linarith : -3 * b < -2 * b)
    have hpsi := ordGe_psiShape (Q := min (min (-2 * b) (-n)) (1 - n - b)) ho hb.le hq2 hq1
      hq0 hs1 hs0 hrge hδ hRD hΦ hhge hu' ((min_le_left _ _).trans (min_le_left _ _))
      (((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith))
      ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
    rw [← e] at hpsi
    exact hpsi.false_of_exact hS0 hSo
      (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
  · have hL0 := ho.add_exact (neg_ne_zero.mpr hR) (by rw [ho.neg hR, hRo]) hM
      (by linarith : -n < -2 * b)
    rw [neg_add_eq_sub] at hL0
    have hu0 : u ≠ 0 := by
      rw [hu]
      exact div_ne_zero hL0.1 hD0
    have huo : ord u = b - n := by
      rw [hu, ho.div hL0.1 hD0, hL0.2, hDo]
      ring
    have hU0 : r ^ 2 * u ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hu0)
    have hUo : ord (r ^ 2 * u ^ 2) = 2 * (b - n) := by
      rw [ho.mul _ _ (pow_ne_zero 2 hr) (pow_ne_zero 2 hu0), ho.pow hr, ho.pow hu0, hro, huo]
      push_cast
      ring
    have hpsi := ordGe_psiShape (Q := min (min (-2 * b) (-n)) (1 - n - b)) ho hb.le hq2 hq1
      hq0 hs1 hs0 hrge hδ hRD hΦ hhge (OrdGe.of_eq huo)
      ((min_le_left _ _).trans (min_le_left _ _))
      (((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith))
      ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
    rcases lt_or_gt_of_ne htie with h5 | h5
    · obtain ⟨hS0, hSo⟩ := ho.add_exact hU0 hUo (OrdGe.of_eq hTo) (by linarith)
      rw [← hstar] at hpsi
      exact hpsi.false_of_exact hS0 hSo
        (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
    · obtain ⟨hS0, hSo⟩ := ho.add_exact hT hTo (OrdGe.of_eq hUo) (by linarith)
      rw [← e] at hpsi
      exact hpsi.false_of_exact hS0 hSo
        (lt_min (lt_min (by linarith) (by linarith)) (by linarith))

/-- The tie `5b = 2n`: the leading terms of the elimination polynomial cancel, `N = y r² h⁵ + R²`
has order `> -2n`, so has `∂_t N = r² h⁴ (∂_t y h + 5 y ∂_t h)`; with `ord ∂_t y = 0` this
forces `ord ∂_t h = -b`, and the chain rule gives `ord h' = -2b ≠ b - n`. -/
theorem false_of_tie (ho : IsOrder ord)
    {r x y δ A₁ A₀ R RD Φ q2 q1 q0 s1 s0 h u aw am e0 c0 dsh dth dzh dty dtN : K}
    {n b : ℚ} (hn3 : n ≤ 3) (hr : r ≠ 0) (hro : ord r = 0) (hx : OrdGe ord x 0) (hy : y ≠ 0)
    (hyo : ord y = 0) (hδ : OrdGe ord δ 0) (hA₁ : OrdGe ord A₁ 0) (hA₀ : OrdGe ord A₀ 0)
    (hR : R ≠ 0) (hRo : ord R = -n) (hRD : OrdGe ord RD (-n)) (hΦ : OrdGe ord Φ (1 - n))
    (hq2 : OrdGe ord q2 0) (hq1 : OrdGe ord q1 0) (hq0 : OrdGe ord q0 0) (hs1 : OrdGe ord s1 0)
    (hs0 : OrdGe ord s0 0) (hh : h ≠ 0) (hho : ord h = -b) (hb : 0 < b) (htie : 5 * b = 2 * n)
    (h4 : (r * h + δ) * u = r * x * h ^ 2 + A₁ * h + A₀ - R)
    (hstar : r ^ 2 * u ^ 2 + r ^ 2 * y * h ^ 3 =
      q2 * h ^ 2 + q1 * h + q0 + (s1 * h + s0) * u - r * RD - (r * h + δ) * Φ)
    (hchain : u = aw * dsh + (e0 * h + c0) * dth + am * dzh) (haw : OrdGe ord aw 0)
    (ham : OrdGe ord am 0) (hc0 : OrdGe ord c0 0) (he0 : e0 ≠ 0) (he0o : ord e0 = 0)
    (hdsh : OrdGe ord dsh (-b)) (hdzh : OrdGe ord dzh (1 - b)) (hdty : dty ≠ 0)
    (hdtyo : ord dty = 0) (h2 : OrdGe ord (2 : K) 0) (h5o : ord (5 : K) = 0)
    (hdtN : ∀ q, OrdGe ord (y * r ^ 2 * h ^ 5 + R ^ 2) q → OrdGe ord dtN q)
    (hdtNe : dtN = r ^ 2 * h ^ 4 * (dty * h + 5 * y * dth)) : False := by
  have hrge : OrdGe ord r 0 := OrdGe.of_eq hro
  have hhge : OrdGe ord h (-b) := OrdGe.of_eq hho
  have hyge : OrdGe ord y 0 := OrdGe.of_eq hyo
  have hrho : ord (r * h) = -b := by rw [ho.mul _ _ hr hh, hro, hho, zero_add]
  obtain ⟨hD0, hDo⟩ := ho.add_exact (mul_ne_zero hr hh) hrho hδ (by linarith : -b < 0)
  have hM : OrdGe ord (r * x * h ^ 2 + A₁ * h + A₀) (-2 * b) :=
    ho.ge_add (ho.ge_add ((ho.ge_mul (ho.ge_mul hrge hx) (ho.ge_pow hhge 2)).mono
      (by push_cast; linarith)) ((ho.ge_mul hA₁ hhge).mono (by linarith))) (hA₀.mono (by linarith))
  have hu : u = (r * x * h ^ 2 + A₁ * h + A₀ - R) / (r * h + δ) := by
    rw [← h4]
    field_simp
  have hL0 := ho.add_exact (neg_ne_zero.mpr hR) (by rw [ho.neg hR, hRo]) hM
    (by linarith : -n < -2 * b)
  rw [neg_add_eq_sub] at hL0
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact div_ne_zero hL0.1 hD0
  have huo : ord u = b - n := by
    rw [hu, ho.div hL0.1 hD0, hL0.2, hDo]
    ring
  -- `eqStar` gives `y h³ + u²` of order `> -3b`
  have hpsi := ordGe_psiShape (Q := min (min (-2 * b) (-n)) (1 - n - b)) ho hb.le hq2 hq1
    hq0 hs1 hs0 hrge hδ hRD hΦ hhge (OrdGe.of_eq huo)
    ((min_le_left _ _).trans (min_le_left _ _))
    (((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith))
    ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
  have hW : OrdGe ord (y * h ^ 3 + u ^ 2) (min (min (-2 * b) (-n)) (1 - n - b)) := by
    have e : y * h ^ 3 + u ^ 2 =
        (q2 * h ^ 2 + q1 * h + q0 + (s1 * h + s0) * u - r * RD - (r * h + δ) * Φ) / r ^ 2 := by
      rw [← hstar]
      field_simp
      ring
    rw [e]
    exact (ho.ge_div hpsi (pow_ne_zero 2 hr)).mono (by rw [ho.pow hr, hro]; simp)
  have hQ3 : -3 * b < min (min (-2 * b) (-n)) (1 - n - b) :=
    lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  -- `N = y r² h⁵ + R²` has order `> -5b`
  have hN : y * r ^ 2 * h ^ 5 + R ^ 2 = (r * h + δ) ^ 2 * (y * h ^ 3 + u ^ 2) -
      y * h ^ 3 * (2 * r * h * δ + δ ^ 2) + 2 * R * (r * x * h ^ 2 + A₁ * h + A₀) -
      (r * x * h ^ 2 + A₁ * h + A₀) ^ 2 := by
    linear_combination (-((r * h + δ) * u + (r * x * h ^ 2 + A₁ * h + A₀ - R))) * h4
  have hD2 : OrdGe ord ((r * h + δ) ^ 2) (2 * -b) := by
    have := ho.ge_pow (OrdGe.of_eq hDo) 2
    push_cast at this
    exact this
  have hinner : OrdGe ord (2 * r * h * δ + δ ^ 2) (-b) :=
    ho.ge_add ((ho.ge_mul (ho.ge_mul (ho.ge_mul h2 hrge) hhge) hδ).mono (by linarith))
      ((ho.ge_pow hδ 2).mono (by push_cast; linarith))
  have hNge : OrdGe ord (y * r ^ 2 * h ^ 5 + R ^ 2)
      (min (2 * -b + min (min (-2 * b) (-n)) (1 - n - b)) (-n - 2 * b)) := by
    rw [hN]
    refine ho.ge_sub (ho.ge_add (ho.ge_sub ((ho.ge_mul hD2 hW).mono (min_le_left _ _))
      ((ho.ge_mul (ho.ge_mul hyge (ho.ge_pow hhge 3)) hinner).mono ?_))
      ((ho.ge_mul (ho.ge_mul h2 (OrdGe.of_eq hRo)) hM).mono ?_))
      ((ho.ge_pow hM 2).mono ?_)
    · refine (min_le_right _ _).trans ?_
      push_cast
      linarith
    · refine (min_le_right _ _).trans ?_
      linarith
    · refine (min_le_right _ _).trans ?_
      push_cast
      linarith
  have hQ5 : -5 * b < min (2 * -b + min (min (-2 * b) (-n)) (1 - n - b)) (-n - 2 * b) :=
    lt_min (by linarith) (by linarith)
  -- `∂_t N` and the order of `∂_t h`
  have hdtN' := hdtN _ hNge
  have hrh4 : r ^ 2 * h ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 4 hh)
  have hrh4o : ord (r ^ 2 * h ^ 4) = -4 * b := by
    rw [ho.mul _ _ (pow_ne_zero 2 hr) (pow_ne_zero 4 hh), ho.pow hr, ho.pow hh, hro, hho]
    push_cast
    ring
  have hZ : OrdGe ord (dty * h + 5 * y * dth)
      (min (2 * -b + min (min (-2 * b) (-n)) (1 - n - b)) (-n - 2 * b) -
        -4 * b) := by
    have e : dty * h + 5 * y * dth = dtN / (r ^ 2 * h ^ 4) := by
      rw [hdtNe]
      field_simp
    rw [e]
    exact (ho.ge_div hdtN' hrh4).mono (le_of_eq (by rw [hrh4o]))
  have hdtyh : ord (-(dty * h)) = -b := by
    rw [ho.neg (mul_ne_zero hdty hh), ho.mul _ _ hdty hh, hdtyo, hho, zero_add]
  have h5y := ho.add_exact (neg_ne_zero.mpr (mul_ne_zero hdty hh)) hdtyh hZ (by linarith)
  rw [neg_add_cancel_left] at h5y
  have hdth0 : dth ≠ 0 := right_ne_zero_of_mul h5y.1
  have h50 : (5 : K) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h5y.1)
  have hdtho : ord dth = -b := by
    have := h5y.2
    rw [ho.mul _ _ (mul_ne_zero h50 hy) hdth0, ho.mul _ _ h50 hy, h5o, hyo] at this
    linarith
  -- the chain rule gives `ord h' = -2b`
  have hlead : e0 * h * dth ≠ 0 := mul_ne_zero (mul_ne_zero he0 hh) hdth0
  have hleado : ord (e0 * h * dth) = -2 * b := by
    rw [ho.mul _ _ (mul_ne_zero he0 hh) hdth0, ho.mul _ _ he0 hh, he0o, hho, hdtho]
    ring
  have hrest : OrdGe ord (aw * dsh + c0 * dth + am * dzh) (-b) :=
    ho.ge_add (ho.ge_add ((ho.ge_mul haw hdsh).mono (by linarith))
      ((ho.ge_mul hc0 (OrdGe.of_eq hdtho)).mono (by linarith)))
      ((ho.ge_mul ham hdzh).mono (by linarith))
  have hu2 := ho.add_exact hlead hleado hrest (by linarith)
  rw [show e0 * h * dth + (aw * dsh + c0 * dth + am * dzh) = u by rw [hchain]; ring, huo] at hu2
  linarith [hu2.2]

/-- With the chain rule and the coordinate partials, the identities `eq4` and `eqStar` are
contradictory (`false_of_bounded`, `tie_of_unbounded`, `false_of_tie`). -/
theorem false_of_mixedOrder (ho : IsOrder ord)
    {r x y δ A₁ A₀ R RD Φ q2 q1 q0 s1 s0 h u aw am e0 c0 dsh dth dzh dty dtN : K}
    {n : ℚ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (hr : r ≠ 0) (hro : ord r = 0) (hx : OrdGe ord x 0)
    (hy : y ≠ 0) (hyo : ord y = 0) (hδ : OrdGe ord δ 0) (hA₁ : OrdGe ord A₁ 0)
    (hA₀ : OrdGe ord A₀ 0) (hR : R ≠ 0) (hRo : ord R = -n) (hRD : OrdGe ord RD (-n))
    (hΦ : OrdGe ord Φ (1 - n)) (hq2 : OrdGe ord q2 0) (hq1 : OrdGe ord q1 0)
    (hq0 : OrdGe ord q0 0) (hs1 : OrdGe ord s1 0) (hs0 : OrdGe ord s0 0)
    (h4 : (r * h + δ) * u = r * x * h ^ 2 + A₁ * h + A₀ - R)
    (hstar : r ^ 2 * u ^ 2 + r ^ 2 * y * h ^ 3 =
      q2 * h ^ 2 + q1 * h + q0 + (s1 * h + s0) * u - r * RD - (r * h + δ) * Φ)
    (hchain : u = aw * dsh + (e0 * h + c0) * dth + am * dzh) (haw : OrdGe ord aw 0)
    (ham : OrdGe ord am 0) (hc0 : OrdGe ord c0 0) (he0 : e0 ≠ 0) (he0o : ord e0 = 0)
    (hpart : h ≠ 0 → OrdGe ord dsh (ord h) ∧ OrdGe ord dth (ord h) ∧ OrdGe ord dzh (ord h + 1))
    (hzero : h = 0 → u = 0) (hdty : dty ≠ 0) (hdtyo : ord dty = 0) (h2 : OrdGe ord (2 : K) 0)
    (h5o : ord (5 : K) = 0)
    (hdtN : ∀ q, OrdGe ord (y * r ^ 2 * h ^ 5 + R ^ 2) q → OrdGe ord dtN q)
    (hdtNe : dtN = r ^ 2 * h ^ 4 * (dty * h + 5 * y * dth)) : False := by
  by_cases hb : h ≠ 0 ∧ ord h < 0
  · obtain ⟨hh, hlt⟩ := hb
    obtain ⟨hdsh, -, hdzh⟩ := hpart hh
    have hho : ord h = -(-ord h) := by ring
    have htie := tie_of_unbounded ho hn3 hr hro hx hy hyo hδ hA₁ hA₀ hR hRo hRD hΦ hq2 hq1 hq0
      hs1 hs0 hh hho (by linarith) h4 hstar
    exact false_of_tie ho hn3 hr hro hx hy hyo hδ hA₁ hA₀ hR hRo hRD hΦ hq2 hq1 hq0 hs1 hs0 hh
      hho (by linarith) htie h4 hstar hchain haw ham hc0 he0 he0o (hdsh.mono (by linarith))
      (hdzh.mono (by linarith)) hdty hdtyo h2 h5o hdtN hdtNe
  · have h0 : h ≠ 0 → 0 ≤ ord h := fun hh => not_lt.mp fun hlt => hb ⟨hh, hlt⟩
    have hhge : OrdGe ord h 0 := by
      by_cases hh : h = 0
      · exact Or.inl hh
      · exact Or.inr (h0 hh)
    have hu : OrdGe ord u 0 := by
      by_cases hh : h = 0
      · exact Or.inl (hzero hh)
      obtain ⟨hdsh, hdth, hdzh⟩ := hpart hh
      have h0' := h0 hh
      rw [hchain]
      have hdzh' : OrdGe ord dzh 0 := hdzh.mono (by linarith)
      exact ho.ge_add (ho.ge_add ((ho.ge_mul haw (hdsh.mono h0')).mono (by simp))
        ((ho.ge_mul (ho.ge_add ((ho.ge_mul (OrdGe.of_eq he0o) hhge).mono (by simp)) hc0)
          (hdth.mono h0')).mono (by simp)))
        ((ho.ge_mul ham hdzh').mono (by simp))
    exact false_of_bounded ho (by linarith) (OrdGe.of_eq hro) hx hδ hA₁ hA₀ hR hRo hhge hu h4

end QS.PeriodicMoment
