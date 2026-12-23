module

public import QS.Statements.HalfSpeedTest
public import QS.Statements.ConicFifthSlots
import QS.Proofs.ConicFifthSlots
import QS.Lib.ConicType
import QS.Data.HalfSpeedPivots
import QS.Proofs.HalfSpeedTestChain
import Mathlib.Tactic.NormNum

/-! On a type 2 conic the half-speed test cannot vanish.

Use `ConicFifthSlots` for one representation and uniqueness to identify it with the
given triple. Seven pivots and four combinations of slots link the
resulting numerator and the P5 rows to the four inputs of the arithmetic
obstruction. In the elimination both phases U,V stay free. We use only
j₂ V = 0 from the selection rule after `ConicFifthSlots`. The degree-four columns read
the shape table that `ConicFifthSlots` checks, `HalfShape.displacement`.

The polynomial identities are in `QS.Data.HalfSpeedLowerJets` and `QS.Data.HalfSpeedPivots`.
See `gen/half_speed_test.py` and `gen/half_speed_pivots.py`. -/

namespace QS.HalfSpeed

open QS.Cert QS.Conic QS.Products

variable {d : PressureData} {J : Set ℝ} {A w l₀ U V : ℝ}

/-- The two alternatives of compatibility give V = 0 or j₂ = 0.
In the absent case recover V at any point from the nonzero conic radius. -/
private theorem selected (h : Arc d J .half A w l₀ U V) (hne : J.Nonempty)
    (hc : d.CompatibleOn J) : eval (base d A w U V) shearWave = 0 := by
  have he : shearWave = [(1, 256 ^ 14 + 256 ^ 8)] := by decide +kernel
  rw [he, eval_cons, eval_nil, add_zero, Int.cast_one, one_mul,
    mono_add_unit _ (256 ^ 14) 8 (by decide), mono_unit]
  change d.profiles.j₂ * V = 0
  exact mul_eq_zero.mpr (h.selected (.inr rfl) hne hc).symm

/-- Seven pivots, B₁₁ to B₃₀. Write q = Q₄[−1], c = C₄₂[0], r = C₄₃[0,1], s = C₄₂[1], t = Q₄[1], u
= Q₄[0] and N = 60 B for the numerator from `ConicFifthSlots`. Modulo the pivots, rawQ = Q₃[0]
− 4ω C₃₂[0], rawM = 10(3ωc − 2Aq) − 30Aω r + 40Aω s − 5u, rawP = 5j₂(q − 6ω r − 4ω s) +
8ω(j₂V) and Breg = 24 N + 480ω(t + 3ω r + 2ω s); I₄ and the quartic coefficients cancel. -/
private theorem inputs (h : Arc d J .half A w l₀ U V) (hne : J.Nonempty)
    (hj : IsPreconnected J) (r : P5Rows d J A w U V pQ2 pQ3 pC32 pQ4 pC42 pC43)
    (hs : eval (base d A w U V) shearWave = 0)
    (hb : eval (base d A w U V) (fifthPoly Pressure.FifthValues.coeffB) = 0) :
    let x := base d A w U V
    eval x rawQ = 0 ∧ eval x rawM = 0 ∧ eval x rawP = 0 ∧ eval x Breg = 0 := by
  let x := base d A w U V
  have iw := (inverses h).2
  have q2 := r.q2.zero h hne hj
  have q3 := r.q3.zero h hne hj
  have c32 := r.c32.zero h hne hj
  have q4 := r.q4.zero h hne hj
  have c42 := r.c42.zero h hne hj
  have c43 := r.c43.zero h hne hj
  have b11 := consequence (x := x) solveB11_check (by decide) ⟨q2 10 1 le_rfl, iw, trivial⟩
  have b02 := consequence (x := x) solveB02_check (by decide) ⟨q2 11 0 (by decide), iw, trivial⟩
  have j2 := consequence (x := x) solveJ2_check (by decide)
    ⟨c32 11 0 (by decide), b11, b02, trivial⟩
  have b12 := consequence (x := x) solveB12_check (by decide)
    ⟨q3 11 0 (by decide), b11, b02, j2, iw, trivial⟩
  have b20 := consequence (x := x) solveB20_check (by decide)
    ⟨q2 9 0 (by decide), b02, iw, trivial⟩
  have pp := consequence (x := x) solvePP_check (by decide)
    ⟨q2 10 0 (by decide), b02, b20, trivial⟩
  have b30 := consequence (x := x) solveB30_check (by decide)
    ⟨q3 9 0 (by decide), b11, b02, j2, b12, b20, pp, iw, trivial⟩
  exact ⟨consequence rawQ_check (by decide)
      ⟨q3 10 0 (by decide), c32 10 0 (by decide), b11, b02, j2, b12, b20, pp, b30, iw, trivial⟩,
    consequence rawM_check (by decide)
      ⟨c42 10 0 (by decide), q4 9 0 (by decide), c43 10 1 le_rfl, c42 11 0 (by decide),
        q4 10 0 (by decide), b11, b02, j2, b12, b20, pp, b30, iw, trivial⟩,
    consequence rawP_check (by decide)
      ⟨q4 9 0 (by decide), c43 10 1 le_rfl, c42 11 0 (by decide), hs,
        b11, b02, j2, b12, b20, pp, b30, trivial⟩,
    consequence Breg_check (by decide)
      ⟨hb, q4 11 0 (by decide), c43 10 1 le_rfl, c42 11 0 (by decide),
        b11, b02, j2, b12, b20, trivial⟩⟩

/-- The degree-four rows read the shape table that `ConicFifthSlots` checks. At the common
point of the four certificate inputs only A, ω, their inverses and I₂ are needed. -/
private theorem nonzero (h : Arc d J .half A w l₀ U V) (hne : J.Nonempty)
    (hj : IsPreconnected J) (hc : d.CompatibleOn J) (hp : Pressure.P5 d J) :
    Pressure.FifthValues.B d.profiles A w U V ≠ 0 := by
  intro hb
  have hz : eval (base d A w U V) (fifthPoly Pressure.FifthValues.coeffB) = 0 := by
    rw [eval_fifthPoly h (by decide +kernel)]
    exact (div_eq_zero_iff.mp hb).resolve_right (by norm_num)
  have r := p5Rows h hp checks2 checks3
    (PressureInput.repT_eqv (env h).guards (four_ok h) HalfShape.check) checks4
  obtain ⟨hq, hm, hp', hb'⟩ := inputs h hne hj r (selected h hne hc) hz
  have he := eval_unitPoint d A w U V [V]
  apply half_B_excluded A w d.profiles.I₂ V h.conic.2.1 h.conic.2.2.1
  · exact (he Breg (by decide +kernel)).trans hb'
  · exact (he rawQ rawQ_below).trans hq
  · exact (he rawM rawM_below).trans hm
  · exact (he rawP rawP_below).trans hp'

end QS.HalfSpeed

namespace QS

/-- The half-speed exclusion with the fifth-row representation theorem as input. -/
public theorem HalfSpeedTest_of (slots : ConicFifthSlots) : HalfSpeedTest := by
  intro d J hne hj hr hc hp A w l₀ U V hcon hw t
  obtain ⟨t', _, ht'⟩ := slots d J hne hj hr hc hp 2 A w l₀ U V hcon hw
  have htype := (PressureData.hasConicOn_iff.mp hcon).2
  have ho := Conic.orbit hr htype
  rw [ho.fifth_unique (ho.infinite hr hne hj) t t', ht' rfl]
  have he : Conic.Speed.half.ratio = 2 := by
    norm_num [Conic.Speed.ratio, Conic.Speed.num, Conic.Speed.den]
  rw [← he] at htype hw
  exact HalfSpeed.nonzero (l₀ := l₀) ⟨hr, htype, hw⟩ hne hj hc hp

public theorem HalfSpeedTest.proof : HalfSpeedTest := HalfSpeedTest_of ConicFifthSlots.proof

end QS
