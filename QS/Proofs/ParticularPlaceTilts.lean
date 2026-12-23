module

public import QS.Proofs.ParticularPlaceOptions
public import QS.Lib.ParticularPlaceShapeSelect
public import QS.Lib.ParticularPlaceShapeDouble
import QS.Proofs.PlaceAffineChecks

/-! Compactness for the two types of poles with bounded spin. -/

public section

namespace QS.PressurePlace.Orbit

open scoped WithZero

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)
  {v : Valuation (d.germField s) ℤᵐ⁰}

include a

open Pole

theorem finite_data :
    FiniteData d.profiles.n (d.coord s 0) (d.germX s) (d.coord s 2) (d.coord s 3) :=
  ⟨a.finite, a.zero⟩

theorem no_fast (hf : All (d.coord s 0) fun v =>
    Fst d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3)) : False := by
  obtain ⟨_, ht⟩ := a.fast_lift hf
  exact Fast.exclude a.motion a.finite_data ht

/-- Linear expansion through the common order-two coefficients. -/
theorem linear_lift {y : ℂ} (hf : All (d.coord s 0) fun v =>
    Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) y) :
    ∃ t u, All (d.coord s 0) fun v => Tilt.Lift v y t u
      (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) := by
  obtain ⟨v, hv, hk⟩ := a.curve.pole a.curve.diff_k_ne
  have hy : y = -1 / 9 ∨ y = 5 / 583 := by
    rcases (hf v hv hk).1.2 with h | h
    · exact .inl h.1
    exact .inr h.1
  obtain ⟨t, u, ht⟩ := a.linear_coeff y hy
  refine ⟨t, u, fun w hw hkw => ?_⟩
  obtain ⟨_, hY, A, ha, hx, hl⟩ := hf w hw hkw
  exact (ht w hw hkw A ha hx hl hY).2

/-- Final affine test when b=2. -/
theorem double_test {y t M : ℂ} (hf : All (d.coord s 0) fun v =>
    Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) y)
    (ht : (d.coord s 0) ^ 2 * (d.coord s 3 - algebraMap ℂ (d.germField s) t) =
      algebraMap ℂ (d.germField s) 2 * algebraMap ℂ (d.germField s) (d.profiles.n : ℂ))
    (hg : d.coord s 2 ^ 2 + d.coord s 3 ^ 2 - 4 * algebraMap ℂ (d.germField s) y *
      (d.coord s 0) ^ 2 = algebraMap ℂ (d.germField s) M)
    (hp : d.coord s 2 = 2 * d.germX s)
    (hr : (t.re : ℂ) = t)
    (hx : d.germX s ^ 2 = algebraMap ℂ (d.germField s) y * (d.coord s 0) ^ 2 -
      algebraMap ℂ (d.germField s) (d.profiles.n : ℂ) ^ 2 -
      algebraMap ℂ (d.germField s) (d.profiles.n : ℂ) * algebraMap ℂ (d.germField s) t /
        (d.coord s 0) ^ 2 -
      algebraMap ℂ (d.germField s) (d.profiles.n : ℂ) ^ 2 / ((d.coord s 0) ^ 2) ^ 2) :
    False := by
  -- The integrated equation for x² already captures what we need
  -- from the norm, and the final exclusion works over ℂ.
  clear hg hr
  obtain ⟨v, hv, hk⟩ := a.curve.pole a.curve.diff_k_ne
  obtain ⟨hprof, _, A, ha, hX, _⟩ := hf v hv hk
  have hy : y = -1 / 9 ∨ y = 5 / 583 := hprof.2.imp And.left And.left
  have hA : A ≠ 0 := by rintro rfl; rw [← ha] at hy; norm_num at hy
  have fit := Affine.double_fit (w := Rows.constants d s) a.motion ht hp hx
  have rows := fit.rows a.motion hv hk (hX.unit hv hA)
    (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve).1 a.c
    (Rows.m_germ a.reg a.mem a.part a.rows.1 a.curve)
  have scale : Affine.ScaleFit false (Rows.constants d s) t y d.profiles.n 0 0 0 0 0 :=
    ⟨a.motion.nn, a.constants_inverse, hprof.1, rfl, rfl, rfl, rfl⟩
  exact Affine.Double.exclude (scale.scaled rows 0) a.motion.nn rfl hy

/-- Affine test for `b ≠ 2` after fixing the real parameters. The numerator is `y·e·z`. -/
theorem linear_test {y t M b c e : ℂ} (hf : All (d.coord s 0) fun v =>
    Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) y)
    (ht : (d.coord s 0) ^ 2 * (d.coord s 3 - algebraMap ℂ (d.germField s) t) =
      algebraMap ℂ (d.germField s) b * algebraMap ℂ (d.germField s) (d.profiles.n : ℂ))
    (hg : d.coord s 2 ^ 2 + d.coord s 3 ^ 2 - 4 * algebraMap ℂ (d.germField s) y *
      (d.coord s 0) ^ 2 = algebraMap ℂ (d.germField s) M)
    (hb : b ≠ 2) (z : d.germField s)
    (hp : d.coord s 2 - algebraMap ℂ (d.germField s) b * d.germX s =
      (2 - algebraMap ℂ (d.germField s) b) * z)
    (hk : z ^ 2 = algebraMap ℂ (d.germField s) y * (d.coord s 0) ^ 2 - algebraMap ℂ (d.germField s) c)
    (hx : (d.coord s 0) ^ 2 * (d.germX s - z) =
      algebraMap ℂ (d.germField s) e * z)
    (hy : y = 5 / 583) (hbr : (b.re : ℂ) = b) (htr : (t.re : ℂ) = t)
    (her : (e.re : ℂ) = e) (hcr : (c.re : ℂ) = c) (hc : 0 < c.re)
    (hn : e ^ 2 * c = (d.profiles.n : ℂ) ^ 2)
    (ha : c + (b - 4) * e * y = (d.profiles.n : ℂ) ^ 2)
    (hs : 2 * (d.profiles.n : ℂ) * t = 4 * e * c - b * e ^ 2 * y) :
    False := by
  -- Given the parameter identities, no further reality, sign or slope guard is needed.
  clear hg hb hbr htr her hcr hc
  obtain ⟨v, hv, hpole⟩ := a.curve.pole a.curve.diff_k_ne
  obtain ⟨hprof, _, A, hA, hX, _⟩ := hf v hv hpole
  have na : A ≠ 0 := by rintro rfl; rw [hy] at hA; norm_num at hA
  have hu := Affine.linear_unit hv hpole (hX.unit hv na) hx
  have hz : z ≠ 0 := by rintro rfl; simp at hu
  have fit := Affine.linear_fit (w := Rows.constants d s) a.motion hz ht hp hk hx
  have rows := fit.rows a.motion hv hpole hu
    (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve).1 a.c
    (Rows.m_germ a.reg a.mem a.part a.rows.1 a.curve)
  obtain ⟨ℓ, U', S, scale, normal⟩ := Affine.Linear.normalize (w := Rows.constants d s)
    a.motion.nn a.constants_inverse hprof.1 hy hn ha hs
  exact Affine.Linear.exclude (scale.scaled rows S) normal

theorem no_linear {y : ℂ} (hf : All (d.coord s 0) fun v =>
    Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) y) : False := by
  obtain ⟨t, u, hl⟩ := a.linear_lift hf
  obtain ⟨b, hb⟩ := a.finite_data.affine (s := t) a.motion (fun v hv hk => (hl v hv hk).1)
  obtain ⟨M, hg⟩ := Tilt.norm a.finite_data hl a.curve
  obtain ⟨hbr, htr⟩ := affine_real a.curve a.motion.nn hb
  by_cases h2 : b = 2
  · subst b
    have hp := Tilt.double a.finite_data a.motion hl hb
    exact a.double_test hf hb hg hp htr (Tilt.double_curve a.motion hb hg hp)
  obtain ⟨z, c, e, f, hp, hk, hx⟩ := Tilt.rational a.finite_data a.motion hl hb h2
  obtain ⟨v, hv, hk'⟩ := a.curve.pole a.curve.diff_k_ne
  have hy : y = -1 / 9 ∨ y = 5 / 583 := by
    rcases (hf v hv hk').1.2 with h | h
    · exact .inl h.1
    exact .inr h.1
  have ny : y ≠ 0 := by rcases hy with rfl | rfl <;> norm_num
  obtain ⟨hx', hn, ha, hs⟩ := Tilt.shape a.motion a.finite_data ny hk hp hx hb hg
  obtain ⟨hy', her, hcr, hc⟩ := shape_real a.curve a.motion.nn hy h2 hbr hp hk hx' hn
  exact a.linear_test hf hb hg h2 z hp hk hx' hy' hbr htr her hcr hc hn ha hs

end QS.PressurePlace.Orbit
