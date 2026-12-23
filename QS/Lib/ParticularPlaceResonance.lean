module

public import QS.Lib.ParticularPlaceDominance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A tilt pole fixes the scale at a finite nonzero curvature.
If the spin has the full quadratic growth then Q₂ leaves just a
quadratic equation in the residue of Dx/x². Otherwise the norm
either is regular or has exactly the order of x². -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {g : F} {r : PressureProfiles} {μ : ℂ}

theorem ord_pow (hx : x ≠ 0) (j : ℕ) : ord v (x ^ j) = (j : ℚ) * ord v x := by
  induction j with
  | zero => simp [(ord_isOrder v).one]
  | succ j ih =>
    rw [pow_succ, (ord_isOrder v).mul _ _ (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem ord_ratio (hx : 1 < v x) (hg : 1 < v g) :
    0 < ord v g / ord v x :=
  div_pos_of_neg_of_neg ((ord_neg (pole_ne hg)).mpr hg) ((ord_neg (pole_ne hx)).mpr hx)

theorem Rows.QIdentity.pole_equation (hq : Rows.QIdentity h r x p Y)
    (m : Motion h (r.n : ℂ) x p Y) (l : Scale h v x⁻¹) (hk : v k = 1)
    (hx : 1 < v x) (hg : 1 < v (p ^ 2 + Y ^ 2))
    (hd : HasLimit v (x⁻¹ * (h.diff x / x)) μ) :
    let α : ℂ := (ord v (p ^ 2 + Y ^ 2) : ℂ) / ord v x
    4 * α * (α + 1) * μ ^ 2 - 10 * α * μ + 2 - 6 * μ = 0 := by
  have hw := l.log (pole_ne hx) (ord_ne_of_pole hx) hd (pole_ne hg)
  have he := hq.finite_equation m l hk hg (h.log_inv (pole_ne hx) hd)
    (limit_inv_mul v (pole_ne hx)) (h.log_inv (pole_ne hg) hw)
  dsimp only
  linear_combination he

theorem Scale.quadratic_spin (l : Scale h v x⁻¹) (m : Motion h n x p Y)
    (hk : v k = 1) (hx : 1 < v x) (hd : HasLimit v (x⁻¹ * (h.diff x / x)) μ) (hne : μ ≠ 1) :
    v (x⁻¹ ^ 2 * Y) = 1 ∧ v (p ^ 2 + Y ^ 2) = v (x ^ 4) := by
  have hv := l.place
  have hu := limit_inv_mul v (pole_ne hx)
  have hy := l.riccati m (h.log_inv (pole_ne hx) hd) hu (l.inv_k hk)
  have h0 : v (x⁻¹ ^ 2 * Y) = 1 := by
    have e := hy.unit hv (by
      simp only [neg_neg, mul_one, one_pow, sub_self, mul_zero, sub_zero]
      exact div_ne_zero (sub_ne_zero.mpr hne) (mul_ne_zero two_ne_zero m.nn))
    rwa [mul_right_comm, map_mul, unit_square (unit_inv hk), mul_one] at e
  have hp := mul_small ((l.same_rate m hk hu).reg hv) l.small
  rw [mul_right_comm, ← sq] at hp
  have hY := unit_square h0
  have hg := v.map_add_eq_of_lt_right ((sq_zero hp).trans_eq hY.symm)
  rw [hY, mul_pow, mul_pow, ← mul_add, ← pow_mul, show 2 * 2 = 4 by decide, inv_pow, map_mul,
    map_inv₀, inv_mul_eq_one₀ (v.ne_zero_iff.mpr (pow_ne_zero _ (pole_ne hx)))] at hg
  exact ⟨h0, hg.symm⟩

theorem Rows.QIdentity.finite_quadratic (hq : Rows.QIdentity h r x p Y)
    (m : Motion h (r.n : ℂ) x p Y) (l : Scale h v x⁻¹) (hk : v k = 1)
    (hx : 1 < v x) (hd : HasLimit v (x⁻¹ * (h.diff x / x)) μ) (hne : μ ≠ 1) :
    40 * μ ^ 2 - 23 * μ + 1 = 0 := by
  obtain ⟨_, he⟩ := l.quadratic_spin m hk hx hd hne
  have hg : 1 < v (p ^ 2 + Y ^ 2) := by
    rw [he, map_pow]
    exact one_lt_pow₀ hx (by decide)
  have ho : ord v (p ^ 2 + Y ^ 2) = 4 * ord v x := by
    have := ord_pow (v := v) (pole_ne hx) 4
    norm_num at this
    rw [← this, ord, ord, he]
  have hh := hq.pole_equation m l hk hx hg hd
  dsimp only at hh
  rw [ho, Rat.cast_mul, mul_div_cancel_right₀ _
    (Rat.cast_ne_zero.mpr (ord_ne_of_pole hx))] at hh
  norm_num at hh
  linear_combination hh / 2

theorem Rows.QIdentity.finite_resonance (hq : Rows.QIdentity h r x p Y)
    (m : Motion h (r.n : ℂ) x p Y) (l : Scale h v x⁻¹) (hk : v k = 1)
    (hx : 1 < v x) (hg : 1 < v (p ^ 2 + Y ^ 2))
    (hd : HasLimit v (x⁻¹ * (h.diff x / x)) 1) :
    v (p ^ 2 + Y ^ 2) = v (x ^ 2) := by
  have he := hq.pole_equation m l hk hx hg hd
  let α := ord v (p ^ 2 + Y ^ 2) / ord v x
  have hh : (2 * (α : ℂ) + 1) * ((α : ℂ) - 2) = 0 := by
    unfold α
    rw [Rat.cast_div]
    dsimp only at he
    linear_combination he / 2
  have hh' : (2 * α + 1) * (α - 2) = 0 := by exact_mod_cast hh
  have hn : 0 < 2 * α + 1 :=
    add_pos (mul_pos (by norm_num) (ord_ratio hx hg)) zero_lt_one
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left hn.ne')
  have hu := (div_eq_iff (ord_ne_of_pole hx)).mp ha
  have ho : ord v (p ^ 2 + Y ^ 2) = ord v (x ^ 2) := by
    rw [ord_pow (pole_ne hx)]
    norm_num
    exact hu
  exact le_antisymm ((ord_le (pow_ne_zero _ (pole_ne hx)) (pole_ne hg)).mp ho.ge)
    ((ord_le (pole_ne hg) (pow_ne_zero _ (pole_ne hx))).mp ho.le)

end QS.PressurePlace
