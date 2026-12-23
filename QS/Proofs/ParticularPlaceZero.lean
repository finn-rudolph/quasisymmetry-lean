module

public import QS.Proofs.ParticularPlaceGrowth
public import QS.Proofs.PlaceZeroSignedSlow
public import QS.Proofs.PlaceZeroSignedComplete
public import QS.Lib.ParticularPlacePairFinal
public import QS.Lib.ParticularPlaceCZeroValue
public import QS.Lib.ParticularPlaceInitial
public import QS.Lib.ParticularPlaceSecondRoot
import Mathlib.Tactic.LinearCombination

/-! Local reductions at curvature zeros. -/

public section

namespace QS.PressurePlace.Orbit

open scoped WithZero

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)
  {v : Valuation (d.germField s) ℤᵐ⁰}

include a

/-- The second possibility with nonzero leading speed. -/
theorem zero_second (hv : IsPlace v) (hk : v (d.coord s 0) < 1) {j b : ℂ}
    (hj : j ^ 2 = -1) (hb : b ≠ 0) (h1 : b ≠ 1)
    (hz : ZeroData v d.profiles.n (d.coord s 0) (d.germX s) (d.coord s 2) (d.coord s 3)
      (2 * (j * b) - j) (j * b) b) : False := by
  apply a.motion.second a.constants_inverse (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve)
    hv hk hj hb h1 hz
  intro he
  change (d.profiles.I₂ : ℂ) ^ 2 - 3 * j * (d.profiles.b 1 1 : ℂ) = 0 at he
  have hs : ((d.profiles.I₂ ^ 2 : ℝ) : ℂ) =
      ((0 : ℝ) : ℂ) + j * ((3 * d.profiles.b 1 1 : ℝ) : ℂ) := by
    push_cast
    linear_combination he
  obtain ⟨hB, hI⟩ := real_sign hj hs
  change (d.profiles.b 1 1 : ℂ) = 0 ∧ (d.profiles.I₂ : ℂ) = 0
  norm_num at hB hI
  simp [hB, hI]

/-- The first possibility with nonzero leading speed. -/
theorem zero_first (hv : IsPlace v) (hk : v (d.coord s 0) < 1) {j b : ℂ}
    (hj : j ^ 2 = -1) (hb : b ≠ 0) (h1 : b ≠ 1)
    (hz : ZeroData v d.profiles.n (d.coord s 0) (d.germX s) (d.coord s 2) (d.coord s 3) j (j * b) b) :
    v (d.coord s 2 ^ 2 + d.coord s 3 ^ 2) ≤ 1 :=
  a.motion.first a.constants_inverse (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve)
    hv hk hj hb h1 hz

/-- Vanishing leading speed. -/
theorem zero_slow (hv : IsPlace v) (hk : v (d.coord s 0) < 1) {j : ℂ}
    (hj : j ^ 2 = -1)
    (hz : ZeroData v d.profiles.n (d.coord s 0) (d.germX s) (d.coord s 2) (d.coord s 3) j j 1) :
    v (d.coord s 2 ^ 2 + d.coord s 3 ^ 2) ≤ 1 ∧
    v (d.germX s - algebraMap ℂ (d.germField s) (j * d.profiles.n) / (d.coord s 0 ^ 2)) ≤ 1 :=
  SignedZero.Slow.slow (u := Rows.constants d s) a.motion a.constants_inverse
    (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve) hv hk hj hz (SignedZero.profile_real hj)

/-- The last one-sided case with vanishing quadrupole residue. The larger signed
component might still have a pole of exponent strictly below two. -/
theorem zero_one_sided (hv : IsPlace v) (hk : v (d.coord s 0) < 1)
    (hp : v (d.coord s 0 ^ 2 * d.coord s 2) < 1)
    (hy : v (d.coord s 0 ^ 2 * d.coord s 3) < 1)
    (j : ℂ) (hj : j ^ 2 = -1)
    (hq : v (d.coord s 2 - algebraMap ℂ (d.germField s) j * d.coord s 3) ≤ v (d.coord s 0 ^ 2)) :
    v (d.coord s 2 + algebraMap ℂ (d.germField s) j * d.coord s 3) ≤ 1 :=
  SignedZero.one_sided (u := Rows.constants d s) a.motion a.constants_inverse
    (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve) hv hk hp hy hj hq (SignedZero.profile_real hj)
    (fun _ _ _ he hf hx => SignedZero.exceptional a hv hk he hf hx)

/-- Vanishing quadrupole residue. -/
theorem zero_vanishing (hv : IsPlace v) (hk : v (d.coord s 0) < 1)
    (hp : v (d.coord s 0 ^ 2 * d.coord s 2) < 1)
    (hy : v (d.coord s 0 ^ 2 * d.coord s 3) < 1) :
    v (d.coord s 2) ≤ 1 ∧ v (d.coord s 3) ≤ 1 ∧
      v (d.coord s 2 ^ 2 + d.coord s 3 ^ 2) ≤ v (d.coord s 0 ^ 2) :=
  pair_final (u := Rows.constants d s) a.motion a.constants_inverse (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve).1
    a.c hv hk hp hy (a.zero_one_sided hv hk hp hy)

theorem zero (hv : IsPlace v) (hk : v (d.coord s 0) < 1) :
    ZeroBounds v d.profiles.n (d.coord s 0 ^ 2) (d.germX s) (d.coord s 2) (d.coord s 3) := by
  obtain ⟨hp, hy⟩ := a.zero_growth hv hk
  obtain ⟨X, P, b, hz⟩ := a.motion.zero_data hv hk hp hy
  have hi := a.q.zero_initial a.motion hv hk hz
  have ha := zero_alternatives hz.eqn (by
    by_cases h0 : (X ^ 2 + 1) * ((X + 2 * (P - X)) ^ 2 + 1) = 0
    · exact .inl h0
    exact .inr ⟨hi.resolve_left h0, zero_CM_initial a.c
      (Rows.m_germ a.reg a.mem a.part a.rows.1 a.curve) a.motion hv hk hz h0⟩)
  obtain ⟨j, hj, rfl, hx⟩ := ha
  by_cases hb : b = 0
  · have hp' := hz.rate
    have hy' := hz.spin
    rw [hb, mul_zero, zero_mul] at hp'
    rw [hb, zero_mul] at hy'
    obtain ⟨hp0, hy0, hg⟩ := a.zero_vanishing hv hk (limit_zero.mp hp') (limit_zero.mp hy')
    exact a.motion.zero_small hv hk hp0 hy0 hg
  have hx' : X = j := by
    rcases hx with he | rfl
    · exact he
    by_cases h1 : b = 1
    · rw [h1, mul_one, two_mul, add_sub_cancel_right]
    exact (a.zero_second hv hk hj hb h1 hz).elim
  subst X
  have hp' := hz.rate
  rw [mul_assoc] at hp'
  apply a.motion.zero_large hv hk hj hb hz.tilt hp' hz.spin
  · by_cases h1 : b = 1
    · rw [h1, mul_one] at hz
      exact (a.zero_slow hv hk hj hz).1
    exact a.zero_first hv hk hj hb h1 hz
  · intro h1
    rw [h1, mul_one] at hz
    exact (a.zero_slow hv hk hj hz).2

end QS.PressurePlace.Orbit
