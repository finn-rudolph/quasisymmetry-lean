module

public import QS.Lib.MomentFieldDependenceSeries
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic
import QS.Lib.MomentFieldCoefficientConst
import QS.Lib.MomentFieldPowerPlace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Data and leading coefficients in the chart `(r, ζ)`

`IsChart` collects the hypotheses at a place over `m = ∞` trivial on `ℝ(w)`, in a field `L`
(the state field) with Puiseux coefficients `coef` in `(κ, δ)` and the dot derivative `d = d/dr`:

* `Y = 2wy`, `N = w' = 2wx` with `N² + Y² = 4w²r`, `w = 4(E - r)`, `e = ζ̇` with
  `e w² N = -4(Y + iN)`;
* `A = -i N r Ÿ`, `J = K + A + Ẏ(Y - rẎ) + σ(Y - rẎ) + μ r Ẏ` and the two equations, cleared of
  `N`: `Ȧ N = 64 i Φ`, `(J/w)˙ N = -64 W + i e A N`;
* `Φ` of order `≥ 1 - n`, `W` of order `-n` with leading coefficient `a + b r`, `b ≠ 0`
  (`W_n(w)`, affine with nonzero slope);
* `Y` of positive degree `ℓ = -ord Y`, and the sign of `i` with `N/Y → i`.

This file proves the leading-coefficient facts: `ord N = ord Y`, `ord e = -2 ord Y`, `n ≤ 3ℓ`,
`(r G G'')' = 0` for `G = coef (ord Y) Y`, the coefficient `J_{2ℓ}` and the comparison in degree
`3ℓ`; and the polynomial comparisons in `r` at infinity.
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

variable {L κ : Type*} [Field L] [Algebra ℝ L] [Field κ] [Algebra ℝ κ]

/-- `A = -i N r Ÿ`. -/
def chartA (d : L → L) (I r Y N : L) : L := -I * N * r * d (d Y)

/-- `J = K + A + Ẏ(Y - rẎ) + σ(Y - rẎ) + μ r Ẏ`. -/
def chartJ (d : L → L) (K₀ σ μ I r Y N : L) : L :=
  K₀ + chartA d I r Y N + d Y * (Y - r * d Y) + σ * (Y - r * d Y) + μ * r * d Y

/-- The chart data at a place over `m = ∞` trivial on `ℝ(w)`: see the module docstring.
`coef q f` is the coefficient of order `q`, `d` the dot derivative `d/dr`. -/
structure IsChart (ord : L → ℚ) (coef : ℚ → L → κ) (δ : κ → κ) (d : L → L)
    (E K₀ σ μ a b : ℝ) (n : ℚ) (I r w Y N e Φ W : L) : Prop where
  ho : IsOrder ord
  hc : IsSeriesCoef ord coef
  hδ : IsRealDeriv δ
  dot : IsDotCoef ord coef δ d
  real : ∀ c : ℝ, c ≠ 0 → ord (algebraMap ℝ L c) = 0
  alg : ∀ q f, IsAlgebraic (IntermediateField.adjoin ℝ ({coef 0 I, coef 0 r} : Set κ)) (coef q f)
  I_sq : I ^ 2 = -1
  r_ne : r ≠ 0
  r_ord : ord r = 0
  d_r : d r = 1
  w_eq : w = 4 * (algebraMap ℝ L E - r)
  w_ne : w ≠ 0
  w_ord : ord w = 0
  N_sq : N ^ 2 + Y ^ 2 = 4 * w ^ 2 * r
  e_eq : e * (w ^ 2 * N) = -4 * (Y + I * N)
  A_eq : d (chartA d I r Y N) * N = 64 * I * Φ
  J_eq : d (chartJ d (algebraMap ℝ L K₀) (algebraMap ℝ L σ) (algebraMap ℝ L μ) I r Y N / w) * N =
    -64 * W + I * e * chartA d I r Y N * N
  n_pos : 0 < n
  Φ_ge : OrdGe ord Φ (1 - n)
  W_ge : OrdGe ord W (-n)
  W_coef : coef (-n) W = algebraMap ℝ κ a + algebraMap ℝ κ b * coef 0 r
  b_ne : b ≠ 0
  Y_ne : Y ≠ 0
  Y_neg : ord Y < 0
  sign : coef (ord Y) N = coef 0 I * coef (ord Y) Y

section Poly

variable {δ : κ → κ}

/-- The derivative of a cubic in `ρ` with constant coefficients. -/
theorem _root_.QS.MomentField.IsRealDeriv.deriv_cubic (hδ : IsRealDeriv δ) {ρ c3 c2 c1 c0 : κ}
    (hρ : δ ρ = 1) (h3 : δ c3 = 0) (h2 : δ c2 = 0) (h1 : δ c1 = 0) (h0 : δ c0 = 0) :
    δ (c3 * ρ ^ 3 + c2 * ρ ^ 2 + c1 * ρ + c0) = 3 * c3 * ρ ^ 2 + 2 * c2 * ρ + c1 := by
  rw [hδ.add, hδ.add, hδ.add, hδ.mul, hδ.mul, hδ.mul, hδ.cube, hδ.sq, hρ, h3, h2, h1, h0]
  ring

/-- A cubic in `ρ` (`δ ρ = 1`) with constant coefficients vanishes only if its leading
coefficient does. -/
theorem _root_.QS.MomentField.IsRealDeriv.cubic_lead_eq_zero [CharZero κ] (hδ : IsRealDeriv δ)
    {ρ c3 c2 c1 c0 : κ}
    (hρ : δ ρ = 1) (h3 : δ c3 = 0) (h2 : δ c2 = 0) (h1 : δ c1 = 0) (h0 : δ c0 = 0)
    (h : c3 * ρ ^ 3 + c2 * ρ ^ 2 + c1 * ρ + c0 = 0) : c3 = 0 := by
  have hz : δ (0 : κ) = 0 := hδ.zero
  have h3' : δ (3 * c3) = 0 := by rw [hδ.mul, hδ.ofNat, h3]; ring
  have h2' : δ (2 * c2) = 0 := by rw [hδ.mul, hδ.ofNat, h2]; ring
  have h6' : δ (6 * c3) = 0 := by rw [hδ.mul, hδ.ofNat, h3]; ring
  have e1 := congrArg δ h
  rw [hδ.deriv_cubic hρ h3 h2 h1 h0, hz] at e1
  have e1' : 0 * ρ ^ 3 + (3 * c3) * ρ ^ 2 + (2 * c2) * ρ + c1 = 0 := by linear_combination e1
  have e2 := congrArg δ e1'
  rw [hδ.deriv_cubic hρ hz h3' h2' h1, hz] at e2
  have e2' : 0 * ρ ^ 3 + 0 * ρ ^ 2 + (6 * c3) * ρ + 2 * c2 = 0 := by linear_combination e2
  have e3 := congrArg δ e2'
  rw [hδ.deriv_cubic hρ hz hz h6' h2', hz] at e3
  have : (6 : κ) * c3 = 0 := by linear_combination e3
  rcases mul_eq_zero.mp this with h6 | h6
  · norm_num at h6
  · exact h6

/-- The affine case ends by comparing degrees. `X (s + t ρ) = -64 (a + b ρ) ω²` with
constants `X, s, t`, `ω = 4(E - ρ)` and `b ≠ 0` is impossible (degree three against one). -/
theorem _root_.QS.MomentField.IsRealDeriv.affine_false [CharZero κ] (hδ : IsRealDeriv δ)
    {ρ X s t : κ} (hρ : δ ρ = 1) (hX : δ X = 0) (hs : δ s = 0) (ht : δ t = 0) {E a b : ℝ}
    (hb : b ≠ 0)
    (h : X * (s + t * ρ) =
      -64 * (algebraMap ℝ κ a + algebraMap ℝ κ b * ρ) * (4 * (algebraMap ℝ κ E - ρ)) ^ 2) :
    False := by
  have hc : ∀ c : ℝ, δ (algebraMap ℝ κ c) = 0 := hδ.const
  have key := hδ.cubic_lead_eq_zero hρ (c3 := 1024 * algebraMap ℝ κ b)
    (c2 := 1024 * (algebraMap ℝ κ a - 2 * algebraMap ℝ κ b * algebraMap ℝ κ E))
    (c1 := 1024 * (algebraMap ℝ κ b * algebraMap ℝ κ E ^ 2 -
      2 * algebraMap ℝ κ a * algebraMap ℝ κ E) + X * t)
    (c0 := 1024 * algebraMap ℝ κ a * algebraMap ℝ κ E ^ 2 + X * s)
    (by simp only [hδ.mul, hδ.ofNat, hc]; ring)
    (by simp only [hδ.mul, hδ.ofNat, hδ.sub, hc]; ring)
    (by simp only [hδ.add, hδ.mul, hδ.ofNat, hδ.sub, hδ.sq, hc, hX, ht]; ring)
    (by simp only [hδ.add, hδ.mul, hδ.ofNat, hδ.sq, hc, hX, hs]; ring)
    (by linear_combination h)
  have : algebraMap ℝ κ b = 0 := by
    rcases mul_eq_zero.mp key with h0 | h0
    · norm_num at h0
    · exact h0
  exact hb ((algebraMap ℝ κ).injective (by rw [this, map_zero]))

end Poly

namespace IsChart

variable [hL : CharZero L] [hκ : CharZero κ] {ord : L → ℚ} {coef : ℚ → L → κ} {δ : κ → κ}
  {d : L → L} {E K₀ σ μ a b : ℝ} {n : ℚ} {I r w Y N e Φ W : L}
  (hX : IsChart ord coef δ d E K₀ σ μ a b n I r w Y N e Φ W)
include hX

theorem ge_real (c : ℝ) : OrdGe ord (algebraMap ℝ L c) 0 := by
  by_cases h : c = 0
  · exact Or.inl (by rw [h, map_zero])
  · exact Or.inr (hX.real c h).ge

theorem ge_ofNat (k : ℕ) [k.AtLeastTwo] : OrdGe ord (OfNat.ofNat k : L) 0 := by
  have := hX.ge_real (OfNat.ofNat k)
  rwa [map_ofNat] at this

theorem I_ne : I ≠ 0 := by
  intro h
  have := hX.I_sq
  rw [h] at this
  norm_num at this

theorem I_ord : ord I = 0 := by
  have h := hX.ho.mul I I hX.I_ne hX.I_ne
  rw [← pow_two, hX.I_sq, hX.ho.neg_one] at h
  linarith

theorem ge_I : OrdGe ord I 0 := OrdGe.of_eq hX.I_ord

theorem ge_r : OrdGe ord r 0 := OrdGe.of_eq hX.r_ord

theorem ge_w : OrdGe ord w 0 := OrdGe.of_eq hX.w_ord

theorem ge_Y : OrdGe ord Y (ord Y) := OrdGe.of_eq rfl

/-- `ι² = -1` for `ι = coef 0 i`. -/
theorem iota_sq : coef 0 I * coef 0 I = -1 := by
  have h := hX.hc.coef_mul_of hX.ge_I hX.ge_I (add_zero 0)
  rw [← pow_two, hX.I_sq] at h
  rw [← h, show (-1 : L) = algebraMap ℝ L (-1) by simp, hX.hc.const]
  simp

theorem iota_ne : coef 0 I ≠ 0 := by
  intro h
  have := hX.iota_sq
  rw [h, zero_mul] at this
  norm_num at this

/-- The coefficient derivation kills `ι`. -/
theorem delta_iota : δ (coef 0 I) = 0 := by
  have hdI : d I = 0 := by
    have h := hX.dot.deriv.sq I
    rw [hX.I_sq, hX.dot.deriv.neg, hX.dot.deriv.one, neg_zero] at h
    -- `0 = 2 I d I`
    have h2 : (2 * I) * d I = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact two_ne_zero h4
      · exact hX.I_ne h4
    · exact h3
  have := hX.dot.top I 0 hX.ge_I
  rw [hdI, hX.hc.coef_zero] at this
  exact this.symm

/-- `δ ρ = 1` for `ρ = coef 0 r`. -/
theorem delta_rho : δ (coef 0 r) = 1 := by
  have := hX.dot.top r 0 hX.ge_r
  rw [hX.d_r, hX.hc.coef_one] at this
  exact this.symm

/-- `ω = coef 0 w = 4(E - ρ)`. -/
theorem coef_w : coef 0 w = 4 * (algebraMap ℝ κ E - coef 0 r) := by
  rw [hX.w_eq, hX.hc.coef_mul_of (hX.ge_ofNat 4) (hX.ho.ge_sub (hX.ge_real E) hX.ge_r)
    (add_zero 0), hX.hc.coef_ofNat, hX.hc.coef_sub, hX.hc.const]

theorem coef_w_ne : coef 0 w ≠ 0 := by
  have := hX.hc.lead w hX.w_ne
  rwa [hX.w_ord] at this

theorem coef_w_inv : coef 0 w⁻¹ = (coef 0 w)⁻¹ := by
  have hwi : OrdGe ord w⁻¹ 0 := OrdGe.of_eq (by rw [hX.ho.inv hX.w_ne, hX.w_ord, neg_zero])
  have h := hX.hc.coef_mul_of hX.ge_w hwi (add_zero 0)
  rw [mul_inv_cancel₀ hX.w_ne, hX.hc.coef_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem delta_omega : δ (coef 0 w) = -4 := by
  rw [hX.coef_w, hX.hδ.mul, hX.hδ.ofNat, hX.hδ.sub, hX.hδ.const, hX.delta_rho]
  ring

/-- The leading coefficient `G = coef (ord Y) Y` of `Y` is nonzero. -/
theorem G_ne : coef (ord Y) Y ≠ 0 := hX.hc.lead Y hX.Y_ne

/-- `N` has the order of `Y`. -/
theorem ge_N : OrdGe ord N (ord Y) := by
  by_cases hN0 : N = 0
  · exact Or.inl hN0
  refine Or.inr (le_of_not_gt fun hlt => ?_)
  have hR : OrdGe ord (4 * w ^ 2 * r - Y ^ 2) (2 * ord Y) := by
    refine hX.ho.ge_sub ?_ ?_
    · refine ((hX.ho.ge_mul (hX.ho.ge_mul (hX.ge_ofNat 4) (hX.ho.ge_pow hX.ge_w 2))
        hX.ge_r)).mono ?_
      have := hX.Y_neg
      simp only [Nat.cast_ofNat, mul_zero, add_zero]
      linarith
    · exact (hX.ho.ge_pow hX.ge_Y 2).mono (by simp)
  have e : N ^ 2 = 4 * w ^ 2 * r - Y ^ 2 := by linear_combination hX.N_sq
  rw [← e] at hR
  exact hR.false_of_exact (pow_ne_zero 2 hN0) (hX.ho.pow hN0 2) (by push_cast; linarith)

theorem N_ne_ord : N ≠ 0 ∧ ord N = ord Y := by
  refine hX.hc.ord_eq_of_coef hX.ge_N ?_
  rw [hX.sign]
  exact mul_ne_zero hX.iota_ne hX.G_ne

theorem N_ne : N ≠ 0 := hX.N_ne_ord.1

theorem N_ord : ord N = ord Y := hX.N_ne_ord.2

/-- `Ẏ` and `Ÿ` keep the order of `Y`; their coefficients are `G'` and `G''`. -/
theorem ge_dY : OrdGe ord (d Y) (ord Y) := hX.dot.ge Y _ hX.ge_Y

theorem ge_ddY : OrdGe ord (d (d Y)) (ord Y) := hX.dot.ge _ _ hX.ge_dY

theorem coef_dY : coef (ord Y) (d Y) = δ (coef (ord Y) Y) := hX.dot.top Y _ hX.ge_Y

theorem coef_ddY : coef (ord Y) (d (d Y)) = δ (δ (coef (ord Y) Y)) := by
  rw [hX.dot.top _ _ hX.ge_dY, hX.coef_dY]

theorem ge_negI : OrdGe ord (-I) 0 := hX.ho.ge_neg hX.ge_I

theorem coef_negI : coef 0 (-I) = -coef 0 I := hX.hc.coef_neg 0 I

/-- `A` has degree at most `2ℓ`, with coefficient `A_{2ℓ} = r G G''`. -/
theorem ge_A : OrdGe ord (chartA d I r Y N) (2 * ord Y) := by
  unfold chartA
  exact (hX.ho.ge_mul (hX.ho.ge_mul (hX.ho.ge_mul hX.ge_negI hX.ge_N) hX.ge_r) hX.ge_ddY).mono
    (by linarith)

theorem coef_A : coef (2 * ord Y) (chartA d I r Y N) =
    coef 0 r * coef (ord Y) Y * δ (δ (coef (ord Y) Y)) := by
  unfold chartA
  have h1 := hX.ho.ge_mul hX.ge_negI hX.ge_N
  have h2 := hX.ho.ge_mul h1 hX.ge_r
  rw [hX.hc.coef_mul_of h2 hX.ge_ddY (by ring : 0 + ord Y + 0 + ord Y = 2 * ord Y),
    hX.hc.coef_mul_of h1 hX.ge_r rfl, hX.hc.coef_mul_of hX.ge_negI hX.ge_N rfl,
    hX.coef_negI, hX.sign, hX.coef_ddY]
  linear_combination (-(coef 0 r) * coef (ord Y) Y * δ (δ (coef (ord Y) Y))) * hX.iota_sq

/-- `W` has exact order `-n`. -/
theorem W_ne_ord : W ≠ 0 ∧ ord W = -n := by
  refine hX.hc.ord_eq_of_coef hX.W_ge ?_
  rw [hX.W_coef]
  intro h0
  have := congrArg δ h0
  rw [hX.hδ.add, hX.hδ.mul, hX.hδ.const, hX.hδ.const, hX.delta_rho, hX.hδ.zero] at this
  apply hX.b_ne
  apply (algebraMap ℝ κ).injective
  rw [map_zero]
  linear_combination this

theorem four_ord : ord (4 : L) = 0 := by
  have := hX.real 4 (by norm_num)
  rwa [map_ofNat] at this

theorem coef_w_sq : coef 0 (w ^ 2) = coef 0 w ^ 2 := by
  rw [pow_two, hX.hc.coef_mul_of hX.ge_w hX.ge_w (add_zero 0), pow_two]

/-- `Y + iN = 4w²r/(Y - iN)`: `e` has order `2ℓ`, with `coef e · ι G² = -8 ρ`. -/
theorem e_facts : OrdGe ord e (-2 * ord Y) ∧
    coef (-2 * ord Y) e * (coef 0 I * coef (ord Y) Y ^ 2) = -8 * coef 0 r := by
  have hYm : OrdGe ord (Y - I * N) (ord Y) :=
    hX.ho.ge_sub hX.ge_Y ((hX.ho.ge_mul hX.ge_I hX.ge_N).mono (by linarith))
  have hcYm : coef (ord Y) (Y - I * N) = 2 * coef (ord Y) Y := by
    rw [hX.hc.coef_sub, hX.hc.coef_mul_of hX.ge_I hX.ge_N (zero_add _), hX.sign]
    linear_combination (-coef (ord Y) Y) * hX.iota_sq
  have hcYm0 : coef (ord Y) (Y - I * N) ≠ 0 := by
    rw [hcYm]
    exact mul_ne_zero two_ne_zero hX.G_ne
  obtain ⟨hYm0, hYmo⟩ := hX.hc.ord_eq_of_coef hYm hcYm0
  have hprod : (Y + I * N) * (Y - I * N) = 4 * w ^ 2 * r := by
    linear_combination (-N ^ 2) * hX.I_sq + hX.N_sq
  have h40 : (4 : L) ≠ 0 := by norm_num
  have h4o := hX.four_ord
  have h4ne : (4 : L) * w ^ 2 * r ≠ 0 :=
    mul_ne_zero (mul_ne_zero h40 (pow_ne_zero 2 hX.w_ne)) hX.r_ne
  have h4o' : ord (4 * w ^ 2 * r) = 0 := by
    rw [hX.ho.mul _ _ (mul_ne_zero h40 (pow_ne_zero 2 hX.w_ne)) hX.r_ne, hX.r_ord,
      hX.ho.mul _ _ h40 (pow_ne_zero 2 hX.w_ne), hX.ho.pow hX.w_ne, hX.w_ord, h4o]
    ring
  have hYp0 : Y + I * N ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact h4ne hprod.symm
  have hYpo : ord (Y + I * N) = -ord Y := by
    have := hX.ho.mul _ _ hYp0 hYm0
    rw [hprod, h4o', hYmo] at this
    linarith
  have hw2N : w ^ 2 * N ≠ 0 := mul_ne_zero (pow_ne_zero 2 hX.w_ne) hX.N_ne
  have hw2No : ord (w ^ 2 * N) = ord Y := by
    rw [hX.ho.mul _ _ (pow_ne_zero 2 hX.w_ne) hX.N_ne, hX.ho.pow hX.w_ne, hX.w_ord, hX.N_ord]
    ring
  obtain ⟨hm40, hm4o⟩ : (-4 : L) ≠ 0 ∧ ord (-4 : L) = 0 :=
    ⟨neg_ne_zero.mpr h40, by rw [hX.ho.neg h40, h4o]⟩
  have hR0 : -4 * (Y + I * N) ≠ 0 := mul_ne_zero hm40 hYp0
  have he0 : e ≠ 0 := by
    intro h0
    have := hX.e_eq
    rw [h0, zero_mul] at this
    exact hR0 this.symm
  have heo : ord e = -2 * ord Y := by
    have h1 := hX.ho.mul _ _ he0 hw2N
    rw [hX.e_eq, hX.ho.mul _ _ hm40 hYp0, hm4o, hYpo, hw2No] at h1
    linarith
  have hge : OrdGe ord e (-2 * ord Y) := OrdGe.of_eq heo
  refine ⟨hge, ?_⟩
  have hw2Nge : OrdGe ord (w ^ 2 * N) (ord Y) := OrdGe.of_eq hw2No
  have hYpge : OrdGe ord (Y + I * N) (-ord Y) := OrdGe.of_eq hYpo
  have E1 := hX.hc.coef_mul_of hge hw2Nge (by ring : -2 * ord Y + ord Y = -ord Y)
  rw [hX.e_eq, hX.hc.coef_mul_of (OrdGe.of_eq hm4o) hYpge (zero_add _),
    hX.hc.coef_mul_of (hX.ho.ge_pow hX.ge_w 2 |>.mono (by simp)) hX.ge_N (zero_add _),
    hX.coef_w_sq, hX.sign] at E1
  have E2 := hX.hc.coef_mul_of hYpge hYm (by ring : -ord Y + ord Y = 0)
  rw [hprod, hcYm, hX.hc.coef_mul_of ((hX.ho.ge_mul (hX.ge_ofNat 4)
    (hX.ho.ge_pow hX.ge_w 2)).mono (by simp)) hX.ge_r (add_zero 0),
    hX.hc.coef_mul_of (hX.ge_ofNat 4) (hX.ho.ge_pow hX.ge_w 2 |>.mono (by simp)) (add_zero 0),
    hX.hc.coef_ofNat, hX.coef_w_sq] at E2
  have hm4c : coef 0 (-4 : L) = -4 := by
    rw [hX.hc.coef_neg, hX.hc.coef_ofNat]
  rw [hm4c] at E1
  have hω := hX.coef_w_ne
  have hG := hX.G_ne
  -- `2 ω² (c_e ι G² + 8 ρ) = 0`
  have key : (2 * coef 0 w ^ 2) * (coef (-2 * ord Y) e * (coef 0 I * coef (ord Y) Y ^ 2) +
      8 * coef 0 r) = 0 := by
    linear_combination (-2 * coef (ord Y) Y) * E1 + 4 * E2
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h (mul_ne_zero two_ne_zero (pow_ne_zero 2 hω))
  · linear_combination h

/-- `Y - r Ẏ` keeps the order of `Y`; its coefficient is `G - ρ G'`. -/
theorem ge_YrdY : OrdGe ord (Y - r * d Y) (ord Y) :=
  hX.ho.ge_sub hX.ge_Y ((hX.ho.ge_mul hX.ge_r hX.ge_dY).mono (by linarith))

theorem coef_YrdY : coef (ord Y) (Y - r * d Y) =
    coef (ord Y) Y - coef 0 r * δ (coef (ord Y) Y) := by
  rw [hX.hc.coef_sub, hX.hc.coef_mul_of hX.ge_r hX.ge_dY (zero_add _), hX.coef_dY]

/-- `J` has degree at most `2ℓ`. -/
theorem ge_J : OrdGe ord (chartJ d (algebraMap ℝ L K₀) (algebraMap ℝ L σ) (algebraMap ℝ L μ)
    I r Y N) (2 * ord Y) := by
  have hq := hX.Y_neg
  unfold chartJ
  refine hX.ho.ge_add (hX.ho.ge_add (hX.ho.ge_add (hX.ho.ge_add
    ((hX.ge_real K₀).mono (by linarith)) hX.ge_A)
    ((hX.ho.ge_mul hX.ge_dY hX.ge_YrdY).mono (by linarith)))
    ((hX.ho.ge_mul (hX.ge_real σ) hX.ge_YrdY).mono (by linarith)))
    ((hX.ho.ge_mul (hX.ho.ge_mul (hX.ge_real μ) hX.ge_r) hX.ge_dY).mono (by linarith))

/-- `J_{2ℓ} = r G G'' + G'(G - r G')`. -/
theorem coef_J : coef (2 * ord Y) (chartJ d (algebraMap ℝ L K₀) (algebraMap ℝ L σ)
    (algebraMap ℝ L μ) I r Y N) =
    coef 0 r * coef (ord Y) Y * δ (δ (coef (ord Y) Y)) +
      δ (coef (ord Y) Y) * (coef (ord Y) Y - coef 0 r * δ (coef (ord Y) Y)) := by
  have hq := hX.Y_neg
  unfold chartJ
  rw [hX.hc.add, hX.hc.add, hX.hc.add, hX.hc.add,
    hX.hc.coef_eq_zero_of_ordGe (hX.ge_real K₀) (by linarith), hX.coef_A,
    hX.hc.coef_mul_of hX.ge_dY hX.ge_YrdY (by ring), hX.coef_dY, hX.coef_YrdY,
    hX.hc.coef_eq_zero_of_ordGe (hX.ho.ge_mul (hX.ge_real σ) hX.ge_YrdY) (by linarith),
    hX.hc.coef_eq_zero_of_ordGe (hX.ho.ge_mul (hX.ho.ge_mul (hX.ge_real μ) hX.ge_r) hX.ge_dY)
      (by linarith)]
  ring

theorem ge_Jw : OrdGe ord (chartJ d (algebraMap ℝ L K₀) (algebraMap ℝ L σ) (algebraMap ℝ L μ)
    I r Y N / w) (2 * ord Y) := by
  have := hX.ho.ge_div hX.ge_J hX.w_ne
  rwa [hX.w_ord, sub_zero] at this

theorem ge_IeAN : OrdGe ord (I * e * chartA d I r Y N * N) (ord Y) :=
  (hX.ho.ge_mul (hX.ho.ge_mul (hX.ho.ge_mul hX.ge_I hX.e_facts.1) hX.ge_A) hX.ge_N).mono
    (by linarith)

theorem neg64_ne_ord : (-64 : L) ≠ 0 ∧ ord (-64 : L) = 0 := by
  have h := hX.real (-64) (by norm_num)
  rw [map_neg, map_ofNat] at h
  exact ⟨by norm_num, h⟩

theorem coef_neg64 : coef 0 (-64 : L) = -64 := by
  rw [hX.hc.coef_neg, hX.hc.coef_ofNat]

/-- `n ≤ 3ℓ` because both `A, J` have degree at most `2ℓ` and `eA` has degree at most zero. -/
theorem three_le : 3 * ord Y ≤ -n := by
  have hq := hX.Y_neg
  have hL : OrdGe ord (d (chartJ d (algebraMap ℝ L K₀) (algebraMap ℝ L σ) (algebraMap ℝ L μ)
      I r Y N / w) * N) (3 * ord Y) :=
    (hX.ho.ge_mul (hX.dot.ge _ _ hX.ge_Jw) hX.ge_N).mono (by linarith)
  have hW : -64 * W = d (chartJ d (algebraMap ℝ L K₀) (algebraMap ℝ L σ) (algebraMap ℝ L μ)
      I r Y N / w) * N - I * e * chartA d I r Y N * N := by
    linear_combination (-1 : L) * hX.J_eq
  have hge : OrdGe ord (-64 * W) (3 * ord Y) := by
    rw [hW]
    exact hX.ho.ge_sub hL (hX.ge_IeAN.mono (by linarith))
  obtain ⟨h64, h64o⟩ := hX.neg64_ne_ord
  obtain ⟨hW0, hWo⟩ := hX.W_ne_ord
  by_contra hlt
  exact hge.false_of_exact (mul_ne_zero h64 hW0)
    (by rw [hX.ho.mul _ _ h64 hW0, h64o, hWo, zero_add]) (lt_of_not_ge hlt)

/-- `A_{2ℓ} = r G G''` is constant. -/
theorem eq9 : δ (coef 0 r * coef (ord Y) Y * δ (δ (coef (ord Y) Y))) = 0 := by
  have h3 := hX.three_le
  have hA := congrArg (coef (3 * ord Y)) hX.A_eq
  rw [hX.hc.coef_mul_of (hX.dot.ge _ _ hX.ge_A) hX.ge_N (by ring), hX.dot.top _ _ hX.ge_A,
    hX.coef_A, hX.sign,
    hX.hc.coef_eq_zero_of_ordGe ((hX.ho.ge_mul (hX.ho.ge_mul (hX.ge_ofNat 64) hX.ge_I)
      hX.Φ_ge)) (by linarith)] at hA
  rcases mul_eq_zero.mp hA with h | h
  · exact h
  · exact absurd h (mul_ne_zero hX.iota_ne hX.G_ne)

/-- In degree `3ℓ`: `(J_{2ℓ}/ω)' · ι G = -64 W_{3ℓ}`. -/
theorem eq10 : δ ((coef 0 r * coef (ord Y) Y * δ (δ (coef (ord Y) Y)) +
      δ (coef (ord Y) Y) * (coef (ord Y) Y - coef 0 r * δ (coef (ord Y) Y))) * (coef 0 w)⁻¹) *
      (coef 0 I * coef (ord Y) Y) = -64 * coef (3 * ord Y) W := by
  have hq := hX.Y_neg
  have h3 := hX.three_le
  have hJ := congrArg (coef (3 * ord Y)) hX.J_eq
  have hwi : OrdGe ord w⁻¹ 0 := OrdGe.of_eq (by rw [hX.ho.inv hX.w_ne, hX.w_ord, neg_zero])
  rw [hX.hc.coef_mul_of (hX.dot.ge _ _ hX.ge_Jw) hX.ge_N (by ring), hX.dot.top _ _ hX.ge_Jw,
    div_eq_mul_inv, hX.hc.coef_mul_of hX.ge_J hwi (add_zero _), hX.coef_J, hX.coef_w_inv,
    hX.sign, hX.hc.add,
    hX.hc.coef_eq_zero_of_ordGe hX.ge_IeAN (by linarith),
    hX.hc.coef_mul_of (OrdGe.of_eq hX.neg64_ne_ord.2) (hX.W_ge.mono h3) (zero_add _),
    hX.coef_neg64, add_zero] at hJ
  exact hJ

end IsChart

end QS.PeriodicMoment
