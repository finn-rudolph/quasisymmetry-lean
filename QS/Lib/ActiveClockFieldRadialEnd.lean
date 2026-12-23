module

public import QS.Lib.ActiveClockFieldCorrectionResult
public import QS.Lib.ActiveClockFieldNormalize
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The differential correction would require a nonzero unit to vanish. -/

public section

namespace QS.ActiveClock.Polar

variable {R : Type*} [CommRing R] {x : ℕ → R} {e j w s : R} {D : Derivation ℤ R R}

theorem wNum_deriv (hj : j ^ 2 = -1) (hd : D j = 0)
    (hk : D (x 0) = 0) (hi : D (x 1) = 0) (hn : D (x 2) = 0)
    (hx : D (x 4) = 0) (hI : D (x 35) = 0) (hz : D (x 43) = -2 * x 43)
    (hp : D (x 5) = x 5 + j*x 12) (hy : D (x 12) = x 12 - j*x 5) :
    D (wNum x j) = 104*j*(x 5+j*x 12) := by
  have hb : D (x 5+j*x 12) = 2*(x 5+j*x 12) := by
    rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hy, hd]
    linear_combination -(x 5) * hj
  have hk₂ : D (x 0 ^ 2) = 0 := by simp [Derivation.leibniz_pow, hk]
  have hi₂ : D (x 1 ^ 2) = 0 := by simp [Derivation.leibniz_pow, hi]
  have hk' : D (x 0 ^ 2 * x 43) = -2 * (x 0 ^ 2 * x 43) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hk₂, hz]
    ring
  have hu : D (-264*(x 0 ^ 2*x 43)*j*(x 5+j*x 12)) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hb, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, hd, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hk', map_neg,
      show D 264 = 0 from D.map_natCast 264]
    ring
  unfold wNum
  rw [map_sub, map_add, map_add, map_add, map_sub, hu]
  simp only [Derivation.leibniz, smul_eq_mul, hp, hy, hd, hx, hn, hI, hi₂,
    show D 80 = 0 from D.map_natCast 80, show D 24 = 0 from D.map_natCast 24,
    show D 164 = 0 from D.map_natCast 164, show D 204 = 0 from D.map_natCast 204,
    show D 48 = 0 from D.map_natCast 48]
  linear_combination -80 * x 12 * hj

theorem correction_difference (hj : j ^ 2 = -1)
    (hl : 2*x 44 = lNum x j) (hs : 4*s = sNum x j)
    (hw : 128*(j*x 44+s) = 104*j*(x 5+j*x 12)) :
    24*j*(x 5+j*x 12) = 0 := by
  unfold lNum at hl
  unfold sNum at hs
  linear_combination hw - 64*j*hl - 32*hs + (64*(x 2*x 1^2) + 128*x 12)*hj

namespace Radial

variable [IsDomain R] (r : Radial x e D)
include r

theorem dw_correction (hd : D j = 0) (hw : x 41 = -j + e*w) (hs : x 42 = 2*j + e*s) :
    D w = j*x 44 + s := by
  have hh := r.dw
  rw [hw, hs, map_add, map_neg, hd, Derivation.leibniz, smul_eq_mul, smul_eq_mul, r.de] at hh
  apply mul_left_cancel₀ r.ne
  linear_combination hh

theorem impossible (hj : j ^ 2 = -1) (hd : D j = 0) : False := by
  obtain ⟨J, W, S, hJ, hD, hw, hs⟩ := r.corrections hj hd
  obtain ⟨hl, h₁, h₂⟩ := r.first_values hJ hw hs
  obtain ⟨d, hd'⟩ := reduce_derivation e D ⟨_, r.de⟩
  let z := residue e x
  let i := reduce e J
  have hi : i ^ 2 = -1 := by unfold i; rw [← map_pow, hJ, map_neg, map_one]
  have hd₀ : d i = 0 := by rw [show d i = _ from hd' J, hD, map_zero]
  have hm (k : ℕ) : d (z k) = reduce e (D (x k)) := hd' _
  have hw₀ : reduce e (x 41) = -i := by
    rw [hw, map_add, map_neg, map_mul, reduce_self, zero_mul, add_zero]
  have hdw : d (wNum z i) = 104*i*(z 5+i*z 12) := by
    apply wNum_deriv hi hd₀
    · exact (hm _).trans ((reduce_zero _ _).mpr r.dk)
    · exact (hm _).trans ((reduce_zero _ _).mpr r.di)
    · refine (hm 2).trans ?_
      rw [r.dn, map_zero]
    · exact (hm _).trans ((reduce_zero _ _).mpr r.dx)
    · refine (hm 35).trans ?_
      rw [r.dI, map_zero]
    · refine (hm 43).trans ?_
      rw [r.dz, map_mul, map_neg, map_ofNat]; rfl
    · refine (hm 5).trans ?_
      rw [r.dp, map_sub, map_mul, hw₀, neg_mul, sub_neg_eq_add]; rfl
    · refine (hm 12).trans ?_
      rw [r.dy, map_add, map_mul, hw₀, neg_mul, ← sub_eq_add_neg]; rfl
  have hw' := congrArg d h₂
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, show d 128 = 0 from d.map_natCast 128,
    mul_zero, add_zero, hd', r.dw_correction hD hw hs, map_add, map_mul, hdw] at hw'
  have he := correction_difference hi hl h₁ hw'
  have hu := ((show IsUnit (24 : Reduction e) from r.u_nat 24 (by decide)).mul
    (unit_sqrt hi)).mul (r.toChart.reduce.unit_B hi)
  exact reduce_nontrivial e r.nonunit (hu.mul_right_eq_zero.mp (by rw [mul_one]; exact he))

end Radial

theorem Scale.radial_impossible {K : Type*} [Field K] [CharZero K] {x : ℕ → K}
    {δ : Derivation ℤ K K} {o : K → ℚ} {e i : K}
    (p : Scale x δ o e) (ha : e * x 40 = 1) (hi : i ^ 2 = -1) (hd : δ i = 0) : False := by
  obtain ⟨_, _, _, h, hj, hd'⟩ := p.normalize ha hi hd
  exact h.impossible hj hd'

end QS.ActiveClock.Polar
