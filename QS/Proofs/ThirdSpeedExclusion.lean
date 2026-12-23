module

public import QS.Statements.ThirdSpeedExclusion
import QS.Data.ThirdSpeedPivots
import QS.Proofs.ThirdSpeedExclusionChain
import Mathlib.Tactic.NormNum

/-! The high cubic on a conic of type 4/3.

Use the P5 recurrence with the cubic in the radial source. With j₂ = 0, seven P4 pivots and
two combinations of the quartic slots give the four inputs to the arithmetic contradiction in
`ThirdSpeedExclusionChain`. Neither phase of the wave is prescribed. The proof leaves the
quartic coefficients and U unsolved and imposes no condition on B₀₃.

The lower jets and the pivot identities are checked in `QS.Data.ThirdSpeedLowerJets` and
`QS.Data.ThirdSpeedPivots`. See `gen/conic_lower.py` and `gen/conic_pivots.py`. -/

namespace QS.ThirdSpeed

open QS.Cert QS.Conic QS.Products

variable {d : PressureData} {J : Set ℝ} {A w l₀ U V : ℝ}

/-- Seven P4 pivots, B₁₁ to B₃₀. Modulo these, rawQ2 = 243 Q₂[−1], rawQ = 3645 Q₃[−1],
and with Cᵢ = C₄₂[i], r = C₄₃[0,1] the quartic coefficients cancel from
rawR = 7873200 (Q₄[−1] − 4Aω C₂ − 2ω r − (4/3)ω C₁) and
rawS = 492075 (Q₄[0] + (20A² + 16/3)ω C₂ + 18Aω r − 4ω C₀ + 4Aω C₁). -/
private theorem inputs (h : Arc d J .third A w l₀ U V) (hne : J.Nonempty)
    (hj : IsPreconnected J) (hj2 : d.profiles.j₂ = 0)
    (r : P5Rows d J A w U V pQ2 pQ3 pC32 pQ4 pC42 pC43) :
    let x := base d A w U V
    eval x rawQ2 = 0 ∧ eval x rawQ = 0 ∧ eval x rawR = 0 ∧ eval x rawS = 0 := by
  let x := base d A w U V
  have j2 : eval x (Quartic.Tables.atom 14) = 0 := by
    simp only [Quartic.Tables.atom, eval_cons, eval_nil, mono_unit, Int.cast_one, one_mul, add_zero]
    exact hj2
  obtain ⟨ia, iw⟩ := inverses h
  have q2 := r.q2.zero h hne hj
  have q3 := r.q3.zero h hne hj
  have c32 := r.c32.zero h hne hj
  have q4 := r.q4.zero h hne hj
  have c42 := r.c42.zero h hne hj
  have c43 := r.c43.zero h hne hj
  have b11 := consequence (x := x) solveB11_check (by decide) ⟨q2 10 1 le_rfl, iw, trivial⟩
  have b02 := consequence (x := x) solveB02_check (by decide) ⟨q2 11 0 (by decide), iw, trivial⟩
  have b20 := consequence (x := x) solveB20_check (by decide)
    ⟨c32 11 0 (by decide), j2, b11, b02, iw, trivial⟩
  have b12 := consequence (x := x) solveB12_check (by decide)
    ⟨q3 11 0 (by decide), j2, b11, b02, b20, iw, trivial⟩
  have pp := consequence (x := x) solvePP_check (by decide)
    ⟨q2 10 0 (by decide), b02, b20, b12, trivial⟩
  have i4 := consequence (x := x) solveI4_check (by decide)
    ⟨c32 10 0 (by decide), j2, b11, b02, b20, b12, pp, iw, trivial⟩
  have b30 := consequence (x := x) solveB30_check (by decide)
    ⟨q3 10 0 (by decide), j2, b11, b02, b20, b12, pp, i4, ia, iw, trivial⟩
  exact ⟨consequence rawQ2_check (by decide) ⟨q2 9 0 (by decide), b02, b20, b12, trivial⟩,
    consequence rawQ_check (by decide)
      ⟨q3 9 0 (by decide), j2, b11, b02, b20, b12, pp, b30, iw, trivial⟩,
    consequence rawR_check (by decide)
      ⟨q4 9 0 (by decide), c42 12 0 (by decide), c43 10 1 le_rfl, c42 11 0 (by decide),
        j2, b11, b02, b20, b12, pp, b30, ia, iw, trivial⟩,
    consequence rawS_check (by decide)
      ⟨q4 10 0 (by decide), c42 12 0 (by decide), c43 10 1 le_rfl, c42 10 0 (by decide),
        c42 11 0 (by decide), j2, b11, b02, b20, b12, pp, b30, ia, iw, trivial⟩⟩

/-- The arithmetic obstruction also covers the zero wave. -/
theorem excluded (h : Arc d J .third A w l₀ U V) (hne : J.Nonempty)
    (hj : IsPreconnected J) (hj2 : d.profiles.j₂ = 0) : ¬ Pressure.P5 d J := by
  intro hp
  obtain ⟨h₂, h₃, h₄, h₀⟩ :=
    inputs h hne hj hj2 (p5Rows h hp checks2 checks3 (four_ok h) checks4)
  have he := eval_unitPoint d A w U V []
  apply third_excluded A w d.profiles.I₂ h.conic.2.1 h.conic.2.2.1
  · exact (he rawQ2 (by decide +kernel)).trans h₂
  · exact (he rawQ rawQ_below).trans h₃
  · exact (he rawR rawR_below).trans h₄
  · exact (he rawS rawS_below).trans h₀

end QS.ThirdSpeed

namespace QS

public theorem ThirdSpeedExclusion.proof : ThirdSpeedExclusion := by
  intro d J hne hj hr hj2 A w l₀ U V hc hw _
  have he : Conic.Speed.third.ratio = 4 / 3 := by
    norm_num [Conic.Speed.ratio, Conic.Speed.num, Conic.Speed.den]
  rw [← he] at hc hw
  exact ThirdSpeed.excluded (l₀ := l₀) (U := U) (V := V) (A := A) (w := w)
    ⟨hr, hc, hw⟩ hne hj hj2

end QS
