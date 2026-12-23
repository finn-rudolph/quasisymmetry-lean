module

public import QS.Lib.ParticularPlaceSignedEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Both lower-degree tests at the sign-cancelling finite Laurent pole. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {c : ℕ → ℂ} {K g : ℂ}

open Face Cert Rows

theorem matches_signed (u : ℕ → ℂ) (K J g : ℂ) :
    let z := putSign J (amplitudes u K 1 1 g 1 (-1))
    (fun i => (signModel i).val z) = z := by
  intro z
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 9 | 10 | 11 | _ + 16 => rfl
  | 4 | 5 | 6 | 7 | 8 | 12 | 13 | 14 | 15 =>
    norm_num [z, signModel, model, Formula.val, putSign, amplitudes, rise]

theorem signed_values (u : ℕ → ℂ) (hK : K ≠ 0) (hj : J ^ 2 = -1)
    (hc : eval (putSign J (amplitudes u K 1 1 (g / 2) 1 (-1)))
      (top (weight 0 1 (-1)) flat 3 0 (signPoly rowC)) = 0)
    (hm : eval (putSign J (amplitudes u K 1 1 (g / 2) 1 (-1)))
      (top (weight 0 1 (-1)) flat 4 0 (signPoly rowM)) = 0) :
    let A := u 35 ^ 2 - 3 * J * u 26
    let d := 2 - 4 * u 25 + 2 * u 27 - u 37
    76 * g + 8 * A + (7 - 3 * d) * K ^ 2 = 0 ∧
    877 * g + 32 * A + (130 - 40 * d) * K ^ 2 = 0 := by
  have ec := check_ok signed_c_check (putSign J (amplitudes u K 1 1 (g / 2) 1 (-1)))
  have em := check_ok signed_m_check (putSign J (amplitudes u K 1 1 (g / 2) 1 (-1)))
  rw [matches_signed u K J (g / 2), hc] at ec
  rw [matches_signed u K J (g / 2), hm] at em
  norm_num only [signedC, signedM, power, Formula.val, putSign, amplitudes, ↓reduceIte] at ec em
  constructor
  · apply mul_left_cancel₀ (sign_ne hj)
    linear_combination -ec / 6 - 24 * u 26 * hj
  · field_simp at em
    linear_combination -em / 8

theorem CIdentity.signed (hc : CIdentity h c x p Y)
    (hm : eval (jet h x p Y c) rowM = 0) (l : Scale h v x⁻¹)
    (hk : v k = 1) (hx : 1 < v x)
    (hp : HasLimit v (x⁻¹ * p) 1) (hd : HasLimit v (x⁻¹ * (h.diff x / x)) 1)
    (hj : J ^ 2 = -1) (hy : HasLimit v (x⁻¹ * Y) (-J))
    (hk' : HasLimit v (k ^ 2) K) (hg : HasLimit v (p ^ 2 + Y ^ 2) g) :
    let A := c 35 ^ 2 - 3 * J * c 26
    let d := 2 - 4 * c 25 + 2 * c 27 - c 37
    76 * g + 8 * A + (7 - 3 * d) * K = 0 ∧
    877 * g + 32 * A + (130 - 40 * d) * K = 0 := by
  obtain ⟨z, hk0, hz⟩ := residue_unit h l.place hk
  have he := signed_unit l.place hj hp hy
  have hn := he.unit l.place (by norm_num)
  have hn' := v.ne_zero_iff.mp (hn.symm ▸ (one_ne_zero : (1 : ℤᵐ⁰) ≠ 0))
  have hq := hg.div he l.place (by norm_num)
  rw [signed_norm l.ne hj, mul_div_cancel_left₀ _ hn'] at hq
  have hu := l.finite_chart (c := c) (Y := p - algebraMap ℂ F J * Y)
    (y := -1) (T := g / 2) (b := -1) hx hk0 hz hp
    (by rw [zpow_neg_one]; exact hq) hd (by rw [zpow_neg_one, inv_inv, neg_neg]; exact hd)
  rw [hk'.unique (hk0.pow l.place 2) l.place]
  exact signed_values c hz hj ((hu.sign J).vanish signed_c_good (signed_zero sign_C hj hc))
    ((hu.sign J).vanish signed_m_good (signed_zero sign_M hj hm))

end QS.PressurePlace
