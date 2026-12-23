module

public import QS.Proofs.PlaceZeroSignedUpper
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common reciprocal scale exists as soon as either s or L has a pole.
When both are regular the equation for Ds bounds W immediately. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Slow

open scoped LaurentSeries WithZero
open Face Cert Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}
variable {L W : F} {X P Z a b : ℂ}

theorem Data.log (d : Data h u J s L W) : h.diff k / k = L := by
  rw [d.speed, mul_div_cancel_left₀ _ d.nk]

theorem Data.make_scale (d : Data h u J s L W)
    (hv : IsPlace v) (hk : v k < 1) (ht : t ≠ 0) (ht' : v t < 1)
    (hl : v (t * L) ≤ 1) : Scale h v t :=
  h.scale hv ht ht' d.nk ((ord_pos d.nk).mpr hk).ne' (by rwa [d.log])

theorem Data.pole_scale (d : Data h u J s L W)
    (hv : IsPlace v) (hk : v k < 1) {r : F}
    (hr : 1 < v r) (hs : v s ≤ v r) (hl : v L ≤ v r)
    (hm : v s = v r ∨ v L = v r) (hk' : v (k ^ 2 * r) < 1) :
    ∃ e X P, ScaleData h v s L r⁻¹ e X P := by
  have nr := pole_ne hr
  have h1 := zero_lt_one.trans hr
  obtain ⟨X,hX⟩ := h.residue hv (show v (r⁻¹ * s) ≤ 1 by
    rwa [← div_eq_inv_mul, map_div₀, div_le_one₀ h1])
  obtain ⟨P,hP⟩ := h.residue hv (show v (r⁻¹ * L) ≤ 1 by
    rwa [← div_eq_inv_mul, map_div₀, div_le_one₀ h1])
  have c := d.make_scale hv hk (inv_ne_zero nr) (limit_zero.mp (limit_inv_pole hr)) (hP.reg hv)
  have ho := (ord_pos d.nk).mpr hk
  have ht := c.log d.nk ho.ne' (show HasLimit v (r⁻¹ * (h.diff k / k)) P by rwa [d.log]) c.ne
  rw [← Rat.cast_div, mul_comm P] at ht
  refine ⟨_,X,P,hk,c,?_,rfl,ht,hX,hP,?_⟩
  · have h2 := pow_ne_zero 2 d.nk
    have hh := (ord_pos (mul_ne_zero h2 nr)).mpr hk'
    rw [(ord_isOrder v).mul _ _ h2 nr, (ord_isOrder v).pow d.nk] at hh
    rw [(ord_isOrder v).inv nr]
    norm_num at hh
    linarith
  · rcases hm with he | he
    · refine .inl (fun h0 => ?_)
      subst X
      have he' := limit_zero.mp hX
      rw [← div_eq_inv_mul, map_div₀, div_lt_one₀ h1] at he'
      exact he'.ne he
    · refine .inr (fun h0 => ?_)
      subst P
      have he' := limit_zero.mp hP
      rw [← div_eq_inv_mul, map_div₀, div_lt_one₀ h1] at he'
      exact he'.ne he

theorem Data.bounded_W (d : Data h u J s L W) (hp : Projected (inputs h u J s L W))
    (hv : IsPlace v) (hk : v k < 1) (hs : v (k ^ 2 * s) < 1)
    (hl : v (k ^ 2 * L) < 1) : v W ≤ 1 := by
  rcases lt_or_ge 1 (max (v s) (v L)) with h0 | h0
  · rcases le_total (v L) (v s) with hL | hS
    · rw [max_eq_left hL] at h0
      obtain ⟨e,X,P,c⟩ := d.pole_scale hv hk h0 le_rfl hL (.inl rfl) hs
      exact c.bounded d hp
    rw [max_eq_right hS] at h0
    obtain ⟨e,X,P,c⟩ := d.pole_scale hv hk h0 hS le_rfl (.inr rfl) hl
    exact c.bounded d hp
  obtain ⟨hs',hl'⟩ := max_le_iff.mp h0
  have hd := (h.log_lt_of_reg hv d.nk ((ord_pos d.nk).mpr hk).ne' hs').le
  rw [d.log] at hd
  have he := v.map_sub_le (hd.trans hl') (v.map_add_le (reg_pow hs' 2)
    (reg_pow (hv.const_le (u 2)) 2))
  rw [d.tilt, add_sub_cancel_left, map_mul, hv.two_n
    (mul_ne_zero (sign_ne d.hj) (left_ne_zero_of_mul_eq_one d.hn)), one_mul] at he
  exact he

end QS.PressurePlace.SignedZero.Slow
