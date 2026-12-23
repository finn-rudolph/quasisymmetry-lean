module

public import QS.Lib.ParticularPlacePolarEval
public import QS.Lib.ParticularPlacePolarScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The open signed face uses just C. On its boundary use the
D³ terms of C together with the D⁴ terms of M. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u q : F} {a : ℚ} {K X : ℂ} {c : ℕ → ℂ}

open Face Rows Cert

theorem PolarScale.strong (z : PolarScale h v p⁻¹ u K a) (hj : J ^ 2 = -1)
    (hx : HasLimit v x X) (hw : v (p * q) ≤ 1)
    (hc : eval (putSign (algebraMap ℂ F J) (jet h x p q c)) (signPoly rowC) = 0) :
    v (p * q) ≤ v u := by
  by_contra! hu
  let w := p * q
  let b := ord v w / ord v u
  have hw' : w ≠ 0 := v.ne_zero_iff.mp ((zero_le.trans_lt hu).ne')
  have h0 := (ord_pos z.nu).mpr z.su
  have hb : 0 ≤ b := div_nonneg ((ordGe_zero.mpr hw).resolve_left hw') h0.le
  have hb' : b < 1 := (div_lt_one h0).mpr ((ord_lt hw' z.nu).mpr hu)
  have hs : v (u / w) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_le.trans_lt hu)]
    exact hu
  have h1 : p⁻¹ * (u / w) * w = p⁻¹ * u := by
    rw [mul_assoc, div_mul_cancel₀ _ hw']
  have hp : p ≠ 0 := by simpa using z.nr
  have hq : HasLimit v ((p⁻¹)⁻¹ * (u / w) ^ (0 : ℤ) * w⁻¹ * q) 1 := by
    rw [inv_inv, zpow_zero, mul_one, mul_right_comm]
    exact limit_mul_inv v hw'
  have l : Chart v p⁻¹ (u / w) wr wu
      (shift w wg (putSign (algebraMap ℂ F J) (jet h x p q c)))
      (polarCoeffs c K X J 1 a b) := by
    apply polar_chart c J z.nr (div_ne_zero z.nu hw') hw' z.sr hs
    · rw [h1]; exact z.scale
    · rw [h1]; exact z.lt
    · rw [h1]; exact z.lr
    · rw [h1, zpow_zero, mul_one]
      exact z.component hw'
    · exact z.base
    · exact z.nk
    · exact hx
    · exact limit_inv_mul v hp
    · exact hq
  have e := l.vanish_shift hw' hw c_polar_bound c_polar_edge c_polar_shift hc
  rw [c_polar_value] at e
  have ha := z.pos
  have hne : (2 * (a : ℂ) + b) ≠ 0 := by
    exact_mod_cast (show 2 * a + b ≠ 0 by linarith)
  have hn' : ((a : ℂ) - b + 1) ≠ 0 := by
    exact_mod_cast (show a - b + 1 ≠ 0 by linarith)
  have hn'' : (2 * (a : ℂ) - b + 2) ≠ 0 := by
    exact_mod_cast (show 2 * a - b + 2 ≠ 0 by linarith)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (sign_ne hj)) one_ne_zero) (pow_ne_zero _ z.nk))
    hne) hn') hn'') e

theorem PolarScale.tie (z : PolarScale h v p⁻¹ u K a) (hj : J ^ 2 = -1)
    (hx : HasLimit v x X) (hw : v (p * q) ≤ v u)
    (hc : eval (putSign (algebraMap ℂ F J) (jet h x p q c)) (signPoly rowC) = 0)
    (hm : eval (putSign (algebraMap ℂ F J) (jet h x p q c)) (signPoly rowM) = 0) :
    False := by
  have hp : p ≠ 0 := by simpa using z.nr
  have hg : v (p * q / u) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr z.nu))]
    exact hw
  obtain ⟨Q, hQ⟩ := h.residue z.scale.place hg
  have l : Chart v p⁻¹ u wr wg
      (shift 1 wg (putSign (algebraMap ℂ F J) (jet h x p q c)))
      (polarCoeffs c K X J Q a 1) := by
    apply polar_chart c J z.nr z.nu one_ne_zero z.sr z.su
    · rw [mul_one]; exact z.scale
    · rw [mul_one]; exact z.lt
    · rw [mul_one]; exact z.lr
    · have he := z.component z.nu
      rw [div_self ((ord_pos z.nu).mpr z.su).ne', Rat.cast_one] at he
      rw [mul_one, zpow_neg_one, inv_one, mul_one]
      exact he
    · exact z.base
    · exact z.nk
    · exact hx
    · exact limit_inv_mul v hp
    · rw [inv_inv, zpow_neg_one, inv_one, mul_one, mul_right_comm, ← div_eq_mul_inv]
      exact hQ
  rw [show ∀ f : ℕ → F, shift 1 wg f = f by intro f; funext; simp [shift]] at l
  have ec := l.vanish c_polar_edge hc
  have em := l.vanish m_polar_bound hm
  rw [c_polar_edge_value] at ec
  rw [m_polar_edge_value] at em
  have ha := z.pos
  have h0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 : ((a : ℂ) + 1) ≠ 0 := by exact_mod_cast (show a + 1 ≠ 0 by linarith)
  have h2 : 2 * (a : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * a + 1 ≠ 0 by linarith)
  have h3 : 3 * (a : ℂ) + 2 ≠ 0 := by exact_mod_cast (show 3 * a + 2 ≠ 0 by linarith)
  have hn := z.nk
  have hn' := sign_ne hj
  simp [h0, h1, h2, h3, hn] at em
  simp [em, h0, h2, hn, hn'] at ec

end QS.PressurePlace
