module

public import QS.Lib.ParticularPlaceBounded
public import QS.Lib.ParticularPlaceQ
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The leading Q₂ equation at a bounded infinity. This determines the
limiting velocity in terms of the common real profile and the local sign. -/

@[expose] public section

namespace QS.PressurePlace

open Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {n J : ℂ}
  {h : Curve F k} {v : Valuation F ℤᵐ⁰} {r : PressureProfiles}

def delta (r : PressureProfiles) : ℝ := r.b 0 2 - r.b 2 0

def dCoef (r : PressureProfiles) : ℂ := 2 - 4 * (r.b 2 0 : ℂ) + 2 * (r.b 0 2 : ℂ) - (r.pp : ℂ)
def fCoef (r : PressureProfiles) : ℂ := -1 + 2 * (r.b 2 0 : ℂ) - 4 * (r.b 0 2 : ℂ) - (r.pp : ℂ)

theorem IsPlace.num (hv : IsPlace v) (j : ℕ) [j.AtLeastTwo] :
    v (OfNat.ofNat j) ≤ 1 := by
  simpa only [map_ofNat] using hv.const_le (OfNat.ofNat j)

theorem limit_num (v : Valuation F ℤᵐ⁰) (j : ℕ) [j.AtLeastTwo] :
    HasLimit v (OfNat.ofNat j) (OfNat.ofNat j) := by
  simpa only [map_ofNat] using limit_const v (OfNat.ofNat j)

theorem qRest_reg (hv : IsPlace v)
    {H x p Y p₁ Y₁ G G₁ G₂ : F} (hH : v H ≤ 1)
    (hx : v x ≤ 1) (hp : v p ≤ 1) (hy : v Y ≤ 1) (hp₁ : v p₁ ≤ 1) (hy₁ : v Y₁ ≤ 1)
    (hg : v G ≤ 1) (hg₁ : v G₁ ≤ 1) (hg₂ : v G₂ ≤ 1) (n d B I pp : ℂ) :
    v (qRest H x p Y p₁ Y₁ G G₁ G₂ (algebraMap ℂ F n) (algebraMap ℂ F d)
      (algebraMap ℂ F B) (algebraMap ℂ F I) (algebraMap ℂ F pp)) ≤ 1 := by
  have hn := hv.const_le n
  have hd := hv.const_le d
  have hi := hv.const_le I
  have hb := hv.const_le B
  have ha := v.map_sub_le (reg_mul (hv.num 4) hg₂)
    (reg_mul (v.map_add_le (reg_mul (hv.num 8) hp) (reg_mul (hv.num 2) hx)) hg₁)
  have ha' := v.map_add_le (v.map_sub_le ha
    (reg_mul (reg_mul (reg_mul (hv.num 4) hx) hp) (v.map_sub_le hg (reg_pow hi 2))))
    (reg_mul (reg_mul (reg_mul (hv.num 8) (reg_pow hn 2)) (reg_pow hH 2)) hg)
  have ht := v.map_sub_le (v.map_add_le (reg_mul hy (reg_pow hi 2)) (reg_mul hy hp₁))
    (reg_mul hp hy₁)
  have he := v.map_sub_le (v.map_add_le (v.map_sub_le (v.map_sub_le (reg_mul (reg_pow hn 2) hd)
    (reg_mul (reg_mul (reg_mul (hv.num 12) hn) hy) hg))
    (reg_mul (reg_mul (reg_mul (hv.num 8) hn) hi) hg))
    (reg_mul (reg_mul (hv.num 4) hn) ht)) (reg_mul (reg_mul (reg_mul (hv.num 12) hn) hb) hp)
  have hu := v.map_add_le (v.map_add_le ha' (reg_mul hH he))
    (reg_mul (reg_mul (hv.num 2) (reg_pow hn 2)) (v.map_sub_le hg (reg_pow hi 2)))
  have hw := v.map_sub_le hu
    (reg_mul (reg_mul (reg_mul (hv.num 4) hn) hy) (v.map_add_le (map_one v).le hd))
  exact v.map_sub_le (v.map_add_le (v.map_add_le hw (reg_mul (reg_mul (hv.num 4) hn) hi))
    (reg_mul (reg_mul (reg_mul (hv.num 12) hx) hy) hb)) (reg_mul (hv.num 2) (hv.const_le pp))

theorem qHead_limit (hv : IsPlace v) {p₁ : F} {a b : ℂ} (hx : HasLimit v x a)
    (hp : HasLimit v p b) (hp₁ : v p₁ < 1) (n d f B : ℂ) :
    HasLimit v (qHead x p p₁ (algebraMap ℂ F n) (algebraMap ℂ F d)
      (algebraMap ℂ F f) (algebraMap ℂ F B)) (qHead a b 0 n d f B) := by
  have hd := limit_zero.mpr hp₁
  have hn := limit_const v n
  have h1 := (hn.pow hv 2).mul (limit_const v f) hv
  have h2 := (((limit_num v 6).mul hn hv).mul hx hv).mul (limit_const v B) hv
  have h3 := (limit_const v d).mul (hx.pow hv 2) hv
  have h4 := ((limit_num v 6).mul hx hv).mul hp hv
  exact (((h1.add h2).add h3).sub h4).add ((limit_num v 2).mul hd hv)

theorem Rows.QIdentity.head_small (hq : QIdentity h r x p Y)
    (m : Motion h (r.n : ℂ) x p Y) (hv : IsPlace v) (hk : 1 < v k)
    (hx : v x ≤ 1) (hl : v (p - x) ≤ 1) (hy : v Y ≤ 1) :
    v (qHead x p (h.diff p) (algebraMap ℂ F (r.n : ℂ)) (algebraMap ℂ F (dCoef r))
      (algebraMap ℂ F (fCoef r)) (algebraMap ℂ F (r.b 1 1 : ℂ))) < 1 := by
  have hp : v p ≤ 1 := by simpa using v.map_add_le hl hx
  have hp₁ := (m.small_deriv hv hk hl hp).le
  have hy₁ := (m.small_deriv hv hk hl hy).le
  have hp₂ := (m.small_deriv hv hk hl hp₁).le
  have hy₂ := (m.small_deriv hv hk hl hy₁).le
  have hki : v (k⁻¹ ^ 2) ≤ 1 := reg_pow (by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ hk).le) _
  have hg := v.map_add_le (reg_pow hp 2) (reg_pow hy 2)
  have hg₁ := reg_mul (hv.num 2) (v.map_add_le (reg_mul hp hp₁) (reg_mul hy hy₁))
  have hg₂ := reg_mul (hv.num 2) (v.map_add_le (v.map_add_le (v.map_add_le
    (reg_pow hp₁ 2) (reg_mul hp hp₂)) (reg_pow hy₁ 2)) (reg_mul hy hy₂))
  have hb := qRest_reg hv hki hx hp hy hp₁ hy₁ hg hg₁ hg₂ r.n (dCoef r) (r.b 1 1) r.I₂ r.pp
  simp only [dCoef, fCoef, map_sub, map_add, map_mul, map_ofNat, map_one, map_neg] at hb ⊢
  unfold QIdentity qJet at hq
  dsimp only at hq
  have he := eq_neg_of_add_eq_zero_right hq
  have hh := v.map_neg _ |>.trans_le hb
  rw [← he, map_mul] at hh
  by_contra! bad
  exact (not_le.mpr ((sq_pole hk).trans_le
    (le_mul_of_one_le_right zero_le bad))) hh

theorem Rows.QIdentity.slope (hq : QIdentity h r x p Y)
    (m : Motion h (r.n : ℂ) x p Y) (hv : IsPlace v) (hk : 1 < v k)
    (hx : HasLimit v x (J * r.n)) (hj : J ^ 2 = -1) {a : ℂ}
    (hl : HasLimit v (p - x) (J * r.n * a)) (hy : v Y ≤ 1) :
    (delta r : ℂ) = 1 / 2 + a + J * (r.b 1 1 : ℂ) := by
  have hp := hl.add hx
  rw [sub_add_cancel] at hp
  have hq' := hq.head_small m hv hk (hx.reg hv) (hl.reg hv) hy
  have he := qHead_limit hv hx hp (m.small_deriv hv hk (hl.reg hv) (hp.reg hv))
    r.n (dCoef r) (fCoef r) (r.b 1 1)
  have h0 := he.unique (limit_zero.mpr hq') hv
  unfold qHead dCoef fCoef at h0
  unfold delta
  rw [Complex.ofReal_sub]
  have hn := m.nn
  field_simp
  apply mul_left_cancel₀ (show (3 : ℂ) * (r.n : ℂ) ^ 2 ≠ 0 from mul_ne_zero (by norm_num)
    (pow_ne_zero _ hn))
  linear_combination -h0 + ((2 - 4 * (r.b 2 0 : ℂ) + 2 * (r.b 0 2 : ℂ) - (r.pp : ℂ) -
    6 * (a + 1)) * (r.n : ℂ) ^ 2) * hj

end

end QS.PressurePlace
