module

public import QS.Proofs.ParticularPlaceC
public import QS.Lib.ParticularPlaceHighFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

public section

namespace QS.PressurePlace.Orbit

open scoped WithZero

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)
  {v : Valuation (d.germField s) ℤᵐ⁰}

include a

theorem constants_inverse : Rows.constants d s 2 * Rows.constants d s 3 = 1 := by
  change (d.profiles.n : ℂ) * ((d.profiles.n⁻¹ : ℝ) : ℂ) = 1
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ a.reg.transverse, Complex.ofReal_one]

theorem zero_tilt (hv : IsPlace v) (hk : v (d.coord s 0) < 1)
    (hx : v ((d.coord s 0)⁻¹ ^ 2) < v (d.germX s)) : False := by
  have m := a.motion
  have hn := m.nk
  have h₀ : 1 < v ((d.coord s 0)⁻¹ ^ 2) := by
    rw [inv_pow, map_inv₀]
    exact (one_lt_inv₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero 2 hn)))).mpr (sq_zero hk)
  have hx' := h₀.trans hx
  have hp := (ord_pos hn).mpr hk
  let b := ord v (d.germX s) / ord v (d.coord s 0)
  have hb : b < -2 := by
    unfold b
    rw [div_lt_iff₀ hp, neg_mul, two_mul, ← (ord_isOrder v).mul _ _ hn hn, ← sq]
    have h1 := (ord_lt (pole_ne hx') (pow_ne_zero 2 (inv_ne_zero hn))).mpr hx
    rw [inv_pow, (ord_isOrder v).inv (pow_ne_zero 2 hn)] at h1
    exact h1
  have hq := (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve).1
  have hm := Rows.m_germ a.reg a.mem a.part a.rows.1 a.curve
  have l := high_limit m rfl a.q hq a.c a.nonzero hv (.inl hk) hx' hx (.inl hb) rfl
  have hb' : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : b + 1 ≠ 0)
  obtain ⟨j, hj, hy⟩ := l.cancel m a.q a.c a.nonzero hp.ne' (hk.trans hx') hb'
  have L : HighSign a.curve v (d.germX s) (d.coord s 2) (d.coord s 3)
      (d.coord s 2 - d.germX s)⁻¹ b j := ⟨l, hj, hb', hy⟩
  have hg := L.reg m a.q a.c hk hb
  obtain ⟨hg', he⟩ := L.kill hn hk hb hq a.c a.constants_inverse hg
  change (d.profiles.I₂ : ℂ) ^ 2 - 3 * j * (d.profiles.b 1 1 : ℂ) = 0 at he
  have hs : ((d.profiles.I₂ ^ 2 : ℝ) : ℂ) =
      ((0 : ℝ) : ℂ) + j * ((3 * d.profiles.b 1 1 : ℝ) : ℂ) := by
    push_cast
    linear_combination he
  obtain ⟨hB, hI⟩ := real_sign hj hs
  norm_num at hB hI
  have hB' : Rows.constants d s 26 = 0 := by change (d.profiles.b 1 1 : ℂ) = 0; simp [hB]
  have hI' : Rows.constants d s 35 = 0 := by change (d.profiles.I₂ : ℂ) = 0; simp [hI]
  have hr := L.reduced hn hk hb hq a.c hB' hI' hg'
  exact L.no_left hn a.constants_inverse hq a.c hm hk hb hr hB' hI'

theorem zero_growth (hv : IsPlace v) (hk : v (d.coord s 0) < 1) :
    v (d.coord s 0 ^ 2 * d.coord s 2) ≤ 1 ∧
    v (d.coord s 0 ^ 2 * d.coord s 3) ≤ 1 :=
  weak_of_small_x a.motion (u := Rows.constants d s) rfl a.q
    (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve).1 a.c hv hk
    (le_of_not_gt (a.zero_tilt hv hk))

end QS.PressurePlace.Orbit
