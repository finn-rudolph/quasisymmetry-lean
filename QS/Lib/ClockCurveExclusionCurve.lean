module

public import QS.Lib.ClockCurveExclusionPlace
public import QS.Lib.ActiveClockFieldActivity
public import QS.Lib.ActiveClockFieldState
import QS.Lib.ActiveClockFieldRates
public import QS.Statements.ActiveClockField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-! The formal curve for the five- and six-order reductions.
All the data live in one ambient Laurent field. -/

@[expose] public section

namespace QS.ClockCurve

open LaurentSeries TaylorField Pressure ActiveClock IntermediateField
open scoped ComplexConjugate

noncomputable section

/-- The genericity condition is only on the series, never on Dk(s). -/
structure Curve where
  d : PressureData
  J : Set ℝ
  s : ℝ
  hr : d.RegularOn J
  hc : d.CompatibleOn J
  hs : s ∈ J
  lvl : ℕ
  three_le : 3 ≤ lvl
  le_four : lvl ≤ 4
  rows : TaylorRowsThrough d s lvl
  active : d.ActiveThroughAt s lvl
  moving : derivative ℂ (taylorAt d.k s) ≠ 0
  finite : d.FiniteClockStateAt s lvl

theorem Curve.two_le (u : Curve) : 2 ≤ u.lvl := le_trans (by decide) u.three_le
theorem Curve.four_le (u : Curve) : 4 ≤ u.lvl + 1 := by have := u.three_le; omega
theorem Curve.rows_six (u : Curve) (h6 : u.lvl = 4) : TaylorRowsThrough u.d u.s 4 := h6 ▸ u.rows
theorem Curve.lvl_cases (u : Curve) : u.lvl = 3 ∨ u.lvl = 4 := by
  have := u.three_le; have := u.le_four; omega

theorem reduce_at (h24 : QS.ActiveClockField) {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}
    (h3 : 3 ≤ r) (h4 : r ≤ 4) (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s r) (ha : d.ActiveThroughAt s r)
    (hk : IsAlgebraic (d.clockField s) (taylorAt d.k s)) :
    ∃ u : Curve, u.d = d ∧ u.J = J ∧ u.s = s ∧ u.lvl = r := by
  obtain ⟨⟨a, ha₀, ha₁⟩, _, _, _, _, _, hf⟩ := h24 d J hr hc s hs r (by omega) h4 h ha
  exact ⟨⟨d, J, s, hr, hc, hs, r, h3, h4, h, ha,
    fun he => ha₁ (flat_iff_D_zero.mpr he a ha₀), hf hk⟩, rfl, rfl, rfl, rfl⟩

/-- Specialization of the reduction at level four. -/
theorem reduce (h24 : QS.ActiveClockField) {d : PressureData} {J : Set ℝ} {s : ℝ}
    (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s 4) (ha : d.ActiveThroughAt s 4)
    (hk : IsAlgebraic (d.clockField s) (taylorAt d.k s)) : Nonempty Curve :=
  (reduce_at h24 (by decide) le_rfl hr hc hs h ha hk).elim fun u _ => ⟨u⟩

namespace Curve

variable (u : Curve)

def k := taylorAt u.d.k u.s
def n : ℂ := u.d.profiles.n
def x := taylorAt u.d.x u.s
def p := taylorAt u.d.pD u.s
def Y := taylorAt u.d.Yc u.s
def T := taylorAt u.d.τ u.s - c u.d.profiles.I₂
def P := derivative ℂ u.k / u.k
def K := u.k ^ 2
def A := u.K * u.x / c u.n
def F := (u.K * (1 + u.x ^ 2 / c u.n ^ 2) + u.K⁻¹) / 2
def G := u.p ^ 2 + u.Y ^ 2
def V := u.K - u.F + c Complex.I * u.A
def z := taylorLaurent (fun l : ℝ => Complex.exp (Complex.I * u.n * l)) u.s
def present (j m : ℕ) := u.d.modes.ActiveAt u.s j m
def cosMode (j m : ℕ) := taylorAt (u.d.modes.a j m) u.s
def sinMode (j m : ℕ) := taylorAt (u.d.modes.b j m) u.s

theorem nk : u.k ≠ 0 := taylor_ne_zero (u.hr.positive _ u.hs).ne'
theorem nK : u.K ≠ 0 := pow_ne_zero _ u.nk
theorem nn : u.n ≠ 0 := Complex.ofReal_ne_zero.mpr u.hr.transverse
theorem cn : c u.n ≠ 0 := (map_ne_zero c).mpr u.nn
theorem nz : u.z ≠ 0 := taylorLaurent_clock_ne_zero _
theorem Dz : derivative ℂ u.z = c (Complex.I * u.n) * u.z := derivative_taylorLaurent_clock _
theorem pn : u.p = u.P + u.x := pD_eq u.hr u.hs
theorem Yn : u.Y = u.T + c u.n / u.K := Yc_eq u.hr u.hs
theorem cK : laurentConj u.K = u.K := by rw [K, k, map_pow, conj_jet]
theorem cx : laurentConj u.x = u.x := conj_jet _ _
theorem cn' : laurentConj (c u.n) = c u.n := conj_real _
theorem cA : laurentConj u.A = u.A := by rw [A, map_div₀, map_mul, u.cK, u.cx, u.cn']
theorem cF : laurentConj u.F = u.F := by
  rw [F, map_div₀, map_ofNat, map_add, map_inv₀, map_mul, map_add, map_one, map_div₀,
    map_pow, map_pow, u.cK, u.cx, u.cn']
theorem cG : laurentConj u.G = u.G := by rw [G, p, Y, map_add, map_pow, map_pow, conj_jet, conj_jet]
theorem cV : laurentConj u.V = u.K - u.F - c Complex.I * u.A := by
  rw [V, map_add, map_sub, map_mul, u.cK, u.cF, u.cA, conj_c, Complex.conj_I, map_neg]
  ring

theorem phase : Phase u.z := by
  refine ⟨u.nz, ?_, laurentConj_clock _⟩
  intro halg
  have h : ∀ v : Place, u.z ∈ v.reg := by
    intro v
    have hb := mem_algebraicClosure_iff.mpr halg
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ Ser),
      IntermediateField.mem_bot] at hb
    obtain ⟨a, ha⟩ := hb
    rw [← ha, algebraMap_C]
    exact v.const _
  obtain ⟨a, ha⟩ := regular_const h
  have hz := u.Dz
  rw [ha, derivative_C, ← ha] at hz
  exact mul_ne_zero ((map_ne_zero c).mpr (mul_ne_zero Complex.I_ne_zero u.nn)) u.nz hz.symm

theorem F_id : 2 * u.K * u.F = u.K ^ 2 + u.A ^ 2 + 1 := by
  have hn := u.cn
  have hk := u.nK
  have h2 := two_ne
  unfold F A
  field_simp

theorem product : u.V * laurentConj u.V = u.F ^ 2 - 1 := by
  have hI : c Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [u.cV, V, ← sq_sub_sq, mul_pow, hI]
  linear_combination -u.F_id

theorem DK : derivative ℂ u.K = 2 * u.K * u.P := by
  rw [K, P, sq, derivative_mul]
  have hn := u.nk
  field_simp
  ring

theorem DK_ne : derivative ℂ u.K ≠ 0 := by
  rw [u.DK, P]
  exact mul_ne_zero (mul_ne_zero two_ne u.nK) (div_ne_zero u.moving u.nk)

theorem Dx : derivative ℂ u.x =
    u.x ^ 2 + c u.n ^ 2 * (1 - u.K⁻¹ ^ 2) + 2 * c u.n * u.Y / u.K := by
  rw [inv_pow, K, ← pow_mul]
  exact D_x u.hr u.hs u.rows

end Curve

end

end QS.ClockCurve
