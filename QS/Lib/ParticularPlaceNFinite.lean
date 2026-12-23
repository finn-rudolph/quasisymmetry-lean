module

public import QS.Lib.ParticularPlaceNError
public import QS.Lib.ParticularPlaceNSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At a resonant finite pole with bounded spin, the seventh degree
coefficient of 360 N is a nonzero constant. This avoids solving Q
for the second rate derivative and differentiating the solved row.
At a pole of the cancelling type the surviving degree is five. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {K g : ℂ}

open Face Cert Rows Formula

theorem n_reg_false (u : ℕ → ℂ) (K : ℂ)
    (he : eval (amplitudes u K 1 1 0 1 1) (top finiteW flat 7 0 nHigh) = 0) : False := by
  let a := amplitudes u K 1 1 0 1 1
  have h1 := check_ok n_reg a
  have h2 : (fun i => ((nominal (c 1) (c 1) zeroF (c 1) zeroF) i).val a) = a := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | _ + 19 => rfl
    | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
      norm_num [a, nominal, jetF_val, zeroF, val, amplitudes, rise]
  rw [h2, he] at h1
  norm_num [val] at h1

theorem Face.NIdentity.reg_false (hn : NIdentity h u x p Y)
    (l : Scale h v x⁻¹) (hk : v k = 1) (hx : 1 < v x)
    (hp : HasLimit v (x⁻¹ * p) 1) (hd : HasLimit v (x⁻¹ * (h.diff x / x)) 1)
    (hy : v Y ≤ 1) : False := by
  obtain ⟨z, hk0, hz⟩ := residue_unit h l.place hk
  have hy' : HasLimit v (x⁻¹ * Y) 0 := limit_zero.mpr (by rw [mul_comm]; exact mul_small hy l.small)
  have ht := hn.small l hx hk0 hz hp hy' hd
  have lo : v (x⁻¹ ^ (7 : ℤ) * eval (jet h x p Y u) nHigh) < 1 := by
    rw [show (7 : ℤ) = 2 + 5 by rfl, zpow_add₀ l.ne, mul_assoc, mul_comm (x⁻¹ ^ (2 : ℤ))]
    exact mul_small ht.le (by simpa using sq_zero l.small)
  have hu := l.finite_chart (c := u) (y := 1) (b := 1) (T := 0) hx hk0 hz hp
    (by rwa [zpow_one]) hd (by rw [zpow_one]; exact h.log_inv (pole_ne hx) hd)
  have he := hu.top_limit n_bound
  rw [zpow_zero, one_mul] at he
  exact n_reg_false u z (he.unique (limit_zero.mpr lo) l.place)

theorem n_sign_values (u : ℕ → ℂ) (K J g : ℂ)
    (he : eval (putSign J (amplitudes u K 1 1 (g / 2) 1 (-1)))
      (top (weight 0 1 (-1)) flat 5 0 (signPoly nHigh)) = 0) :
    let A := u 35 ^ 2 - 3 * J * u 26
    let d := 2 - 4 * u 25 + 2 * u 27 - u 37
    (-716) * A - 335 * d * K ^ 2 - 8932 * g + 1220 * K ^ 2 = 0 := by
  let a := putSign J (amplitudes u K 1 1 (g / 2) 1 (-1))
  have hh := check_ok n_sign_check a
  have ha : (fun i => ((nominal (c 1) (c 1) (x 12) (c 1) (c (-1))) i).val a) = a := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | _ + 19 => rfl
    | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
      norm_num [a, nominal, jetF_val, putSign, val, amplitudes, rise]
  rw [ha, he] at hh
  norm_num only [a, nSign, power, val, putSign, amplitudes, ↓reduceIte] at hh
  linear_combination -hh / 8

theorem Face.NIdentity.signed (hn : NIdentity h u x p Y) (l : Scale h v x⁻¹)
    (hk : v k = 1) (hx : 1 < v x)
    (hp : HasLimit v (x⁻¹ * p) 1) (hd : HasLimit v (x⁻¹ * (h.diff x / x)) 1)
    (hj : J ^ 2 = -1) (hy : HasLimit v (x⁻¹ * Y) (-J))
    (hk' : HasLimit v (k ^ 2) K) (hg : HasLimit v (p ^ 2 + Y ^ 2) g) :
    let A := u 35 ^ 2 - 3 * J * u 26
    let d := 2 - 4 * u 25 + 2 * u 27 - u 37
    (-716) * A - 335 * d * K - 8932 * g + 1220 * K = 0 := by
  obtain ⟨z, hk0, hz⟩ := residue_unit h l.place hk
  have he := signed_unit l.place hj hp hy
  have hu := he.unit l.place (by norm_num)
  have hu' := v.ne_zero_iff.mp (hu.symm ▸ (one_ne_zero : (1 : ℤᵐ⁰) ≠ 0))
  have hq := hg.div he l.place (by norm_num)
  rw [signed_norm l.ne hj, mul_div_cancel_left₀ _ hu'] at hq
  have hl := l.finite_chart (c := u) (Y := p - algebraMap ℂ F J * Y)
    (y := -1) (T := g / 2) (b := -1) hx hk0 hz hp
    (by rw [zpow_neg_one]; exact hq) hd (by rw [zpow_neg_one, inv_inv, neg_neg]; exact hd)
  rw [hk'.unique (hk0.pow l.place 2) l.place]
  have ht := (hl.sign J).top_limit n_sign_bound
  rw [zpow_zero, one_mul, signPoly_eval sign_N _
    (by simp only [putSign, ↓reduceIte, ← map_pow, hj, map_neg, map_one]),
    signed_jet h x p Y hj u] at ht
  exact n_sign_values u z J g (ht.unique (limit_zero.mpr (hn.small l hx hk0 hz hp hy hd)) l.place)

end QS.PressurePlace
