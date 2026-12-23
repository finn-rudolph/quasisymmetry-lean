module

public import QS.Statements.FullSpeedTest
public import QS.Statements.ConicFifthSlots
import QS.Proofs.ConicFifthSlots
import QS.Lib.ConicType
import QS.Data.FullSpeedPivots
import QS.Proofs.FullSpeedTestChain
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-! Full speed with a quadratic wave.

Use P5 through the six columns of `FullSpeedLowerJets`. The combinations
in `FullSpeedPivots` give ten early and four late solves, and transport
the two actual numerators from `ConicFifthSlots` to the arithmetic in `FullSpeedTestChain`. See
`gen/full_speed.py` and `gen/full_speed_pivots.py`.

We eliminate the third pole using two Q₄ slots, without dividing by I₂. The fourth pole
remains in L₈₃ until H has been used in `regular_tests_excluded`. -/

namespace QS.FullSpeed

open QS.Cert QS.Conic QS.Pressure.FifthValues QS.Products

variable {d : PressureData} {J : Set ℝ} {A w l₀ U V : ℝ}

private abbrev Rows (d : PressureData) (J : Set ℝ) (A w U V : ℝ) :=
  P5Rows d J A w U V pQ2 pQ3 pC32 pQ4 pC42 pC43

/-- All raw arithmetic inputs use only the first six coordinates of `ConicFifthSlots`. -/
private theorem arith_eval (h : Arc d J .full A w l₀ U V) {p : CPoly}
    (hb : below 6 p = true) :
    eval (pt1 A w d.profiles.I₂ V) p = eval (base d A w U V) (fifthPoly p) := by
  have hb' : below 22 p = true := by
    simp only [below, List.all_eq_true, Nat.blt_eq] at hb ⊢
    exact fun t ht => (hb t ht).trans (by decide)
  rw [eval_fifthPoly h hb']
  exact eval_below _ _ _ _ hb (by intro i hi; interval_cases i <;> rfl)

/-- P4 pivots, including the equation U = 0, and the two unit guards. -/
private structure Early (x : ℕ → ℝ) : Prop where
  ia : eval x inverseA = 0
  iw : eval x inverseW = 0
  b03 : eval x (Quartic.Tables.atom 23) = 0
  b11 : eval x solveB11 = 0
  b21 : eval x solveB21 = 0
  b02 : eval x solveB02 = 0
  b20 : eval x solveB20 = 0
  j2 : eval x solveJ2 = 0
  b12 : eval x solveB12 = 0
  pp : eval x solvePP = 0
  i4 : eval x solveI4 = 0
  b30 : eval x solveB30 = 0
  u : eval x solveU = 0

private theorem early (h : Arc d J .full A w l₀ U V) (hne : J.Nonempty)
    (hj : IsPreconnected J) (hc : d.CompatibleOn J) (r : Rows d J A w U V) :
    Early (base d A w U V) := by
  let x := base d A w U V
  have b03 : eval x (Quartic.Tables.atom 23) = 0 := by
    simp only [Quartic.Tables.atom, eval_cons, eval_nil, mono_unit, Int.cast_one, one_mul, add_zero]
    exact hc.2.1
  obtain ⟨ia, iw⟩ := inverses h
  have q2 := r.q2.zero h hne hj
  have c32 := r.c32.zero h hne hj
  have q3 := r.q3.zero h hne hj
  have b11 := consequence (x := x) solveB11_check (by decide) ⟨q2 10 1 le_rfl, iw, trivial⟩
  have b21 := consequence (x := x) solveB21_check (by decide)
    ⟨c32 10 1 le_rfl, b03, b11, iw, trivial⟩
  have b02 := consequence (x := x) solveB02_check (by decide)
    ⟨q2 11 0 (by decide), iw, trivial⟩
  have b20 := consequence (x := x) solveB20_check (by decide)
    ⟨q3 9 0 (by decide), b02, iw, trivial⟩
  have j2 := consequence (x := x) solveJ2_check (by decide)
    ⟨c32 11 0 (by decide), b11, b02, b20, trivial⟩
  have b12 := consequence (x := x) solveB12_check (by decide)
    ⟨q3 11 0 (by decide), b11, b02, b20, j2, iw, trivial⟩
  have pp := consequence (x := x) solvePP_check (by decide)
    ⟨q2 10 0 (by decide), b02, b20, trivial⟩
  have i4 := consequence (x := x) solveI4_check (by decide)
    ⟨c32 10 0 (by decide), b11, b02, b20, j2, b12, pp, iw, trivial⟩
  have b30 := consequence (x := x) solveB30_check (by decide)
    ⟨q3 10 0 (by decide), b11, b02, b20, j2, b12, pp, i4, ia, iw, trivial⟩
  have u := consequence (x := x) solveU_check (by decide)
    ⟨q3 10 1 le_rfl, b03, b11, b21, iw, trivial⟩
  exact ⟨ia, iw, b03, b11, b21, b02, b20, j2, b12, pp, i4, b30, u⟩

/-- Compatibility selects the zero wave or zero shear. In the latter
case the pivots for j₂ and B₁₂ give the second value of V. -/
private theorem branches (h : Arc d J .full A w l₀ U V) (hne : J.Nonempty)
    (hc : d.CompatibleOn J) (e : Early (base d A w U V)) :
    V = 0 ∨ 4 * V = w * (1 - 2 * A * d.profiles.I₂ ^ 2) := by
  apply (h.selected (Or.inl rfl) hne hc).imp_right
  intro hj
  have j2 : eval (base d A w U V) (Quartic.Tables.atom 14) = 0 := by
    simp only [Quartic.Tables.atom, eval_cons, eval_nil, mono_unit, Int.cast_one, one_mul, add_zero]
    exact hj
  have hv : eval (pt1 A w d.profiles.I₂ V) relV1 = 0 := by
    rw [arith_eval h (by decide +kernel)]
    exact consequence waveLaw_check (by decide) ⟨j2, e.j2, e.b12, trivial⟩
  simp [relV1, mono_eq_prod8, Finset.prod_range_succ, digit, pt1] at hv
  linear_combination hv

/-- 6F = ω⁻² (2 Q₄[−1] − A Q₄[−2]), with the early pivots imposed. -/
private theorem third_pole (h : Arc d J .full A w l₀ U V) (hne : J.Nonempty)
    (hj : IsPreconnected J) (r : Rows d J A w U V) (e : Early (base d A w U V)) :
    eval (base d A w U V) rawF = 0 := by
  have q4 := r.q4.zero h hne hj
  exact consequence rawF_check (by decide)
    ⟨q4 9 0 (by decide), q4 8 0 (by decide), e.b03, e.b11, e.b02, e.b20,
      e.j2, e.b12, e.pp, e.b30, e.iw, trivial⟩

/-- Only four fourth-order pivots enter D, H and L₈₃. All three
identities use the third pole but keep the fourth one. -/
private theorem late (h : Arc d J .full A w l₀ U V) (hne : J.Nonempty)
    (hj : IsPreconnected J) (r : Rows d J A w U V) (e : Early (base d A w U V))
    (hf : eval (base d A w U V) rawF = 0)
    (hh : eval (base d A w U V) (fifthPoly coeffH) = 0)
    (hl : eval (base d A w U V) (fifthPoly coeffL) = 0) :
    let x := base d A w U V
    eval x inputD = 0 ∧ eval x inputH = 0 ∧ eval x inputL = 0 := by
  let x := base d A w U V
  obtain ⟨ia, iw, b03, b11, b21, b02, b20, j2, b12, pp, i4, b30, u⟩ := e
  have c42 := r.c42.zero h hne hj
  have c43 := r.c43.zero h hne hj
  have q4 := r.q4.zero h hne hj
  have b04 := consequence (x := x) solveB04_check (by decide)
    ⟨c43 10 1 le_rfl, b03, b11, b02, b20, j2, b12, pp, i4, b30, ia, iw, trivial⟩
  have b22 := consequence (x := x) solveB22_check (by decide)
    ⟨c42 11 0 (by decide), b03, b11, b02, b20, j2, b12, pp, i4, b30, b04, ia, iw, trivial⟩
  have b40 := consequence (x := x) solveB40_check (by decide)
    ⟨q4 11 0 (by decide), b03, b11, b02, b20, j2, b12, pp, i4, b30, b22, ia, iw, trivial⟩
  have pp2 := consequence (x := x) solvePP2_check (by decide)
    ⟨q4 10 0 (by decide), b03, b11, b02, b20, j2, b12, pp, i4, b30, b22, ia, iw, trivial⟩
  exact ⟨consequence inputD_check (by decide)
      ⟨c42 10 0 (by decide), hf, b03, b11, b02, b20, j2, b12, pp, i4, b30, b04, pp2, ia, iw, trivial⟩,
    consequence inputH_check (by decide)
      ⟨hh, hf, b11, b21, b02, b20, j2, b12, pp, i4, b30, u, b22, ia, iw, trivial⟩,
    consequence inputL_check (by decide)
      ⟨hl, hf, b11, b21, b02, b20, j2, b12, pp, i4, b30, u, b04, b22, b40, pp2, ia, iw, trivial⟩⟩

/-- The arithmetic obstruction at the point of the given P5 data. -/
private theorem nonzero (h : Arc d J .full A w l₀ U V) (hne : J.Nonempty)
    (hj : IsPreconnected J) (hc : d.CompatibleOn J) (hp : Pressure.P5 d J) :
    H d.profiles A w U V ≠ 0 ∨ L d.profiles A w U V ≠ 0 := by
  by_cases hh : H d.profiles A w U V = 0
  · right
    intro hl
    have hh' : eval (base d A w U V) (fifthPoly coeffH) = 0 := by
      rw [eval_fifthPoly h (by decide +kernel)]
      exact (div_eq_zero_iff.mp hh).resolve_right (by norm_num)
    have hl' : eval (base d A w U V) (fifthPoly coeffL) = 0 := by
      rw [eval_fifthPoly h (by decide +kernel)]
      exact (div_eq_zero_iff.mp hl).resolve_right (by norm_num)
    have r := p5Rows h hp checks2 checks3 (four_ok h) checks4
    have e := early h hne hj hc r
    have hf := third_pole h hne hj r e
    obtain ⟨hd, hH, hL⟩ := late h hne hj r e hf hh' hl'
    apply regular_tests_excluded A w d.profiles.I₂ V h.conic.2.1 h.conic.2.2.1 (branches h hne hc e)
    · exact (eval_unitPoint d A w U V [V] rawF (by decide +kernel)).trans hf
    · exact (arith_eval h (p := rawD) (by decide +kernel)).trans hd
    · exact (arith_eval h (p := Hreg) (by decide +kernel)).trans hH
    · exact (arith_eval h (p := L83) (by decide +kernel)).trans hL
  · exact Or.inl hh

end QS.FullSpeed

namespace QS

/-- Use `ConicFifthSlots` once to obtain a representation. Conic independence identifies
the three expansions with those of the arbitrary supplied triple. -/
public theorem FullSpeedTest_of (slots : ConicFifthSlots) : FullSpeedTest := by
  intro d J hne hj hr hc hp A w l₀ U V hcon hw t
  obtain ⟨t', ht, _⟩ := slots d J hne hj hr hc hp 1 A w l₀ U V hcon hw
  have htype := (PressureData.hasConicOn_iff.mp hcon).2
  have ho := Conic.orbit hr htype
  rw [ho.fifth_unique (ho.infinite hr hne hj) t t', (ht rfl).1, (ht rfl).2]
  have he : Conic.Speed.full.ratio = 1 := by
    norm_num [Conic.Speed.ratio, Conic.Speed.num, Conic.Speed.den]
  rw [← he] at htype hw
  exact FullSpeed.nonzero (l₀ := l₀) ⟨hr, htype, hw⟩ hne hj hc hp

public theorem FullSpeedTest.proof : FullSpeedTest := FullSpeedTest_of ConicFifthSlots.proof

end QS
