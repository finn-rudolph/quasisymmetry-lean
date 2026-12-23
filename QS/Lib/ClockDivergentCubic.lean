module

public import QS.Lib.ClockEndBalanceFast
public import QS.Lib.ClockDivergentJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Cancel the growing (3,3) oscillation *before* projecting. For every
r > 1/3 the index-one pair grows strictly more slowly than k³. Thus
neither pair needs a separate jet or an assumption on its amplitude. -/

public section

namespace QS.ClockCurve.Curve.Divergent

open ActiveClock MomentField

variable {u : Curve} {w : EndPlace u}

theorem first_cubic (w : EndPlace u) :
    OrdGe w.o (u.cosMode 3 1) (w.o u.z) ∧ OrdGe w.o (u.sinMode 3 1) (w.o u.z) := by
  have hm : TransportPairs.slot 3 1 := by unfold TransportPairs.slot; decide
  refine ⟨?_,?_⟩
  all_goals
    by_cases ha : u.present 3 1
    · have he := w.phase_exact (by decide) hm ha
      simp only [Nat.cast_one,one_mul] at he
      first | exact OrdGe.of_eq he.1.2 | exact OrdGe.of_eq he.2.2
    · have hz := inactive_zero u.hr u.hs (by decide) hm ha
      first | exact Or.inl hz.1 | exact Or.inl hz.2

theorem cubic_drop (J : IntegerJet w 1 3) (hr : 1/3 < w.index u.k) :
    J.coeff 3 (u.k⁻¹^6 * (24 * (9 * u.sinMode 3 3 - u.sinMode 3 1))) -
    Complex.I * J.coeff 3 (u.k⁻¹^6 * (72 * (u.cosMode 3 1 - 3 * u.cosMode 3 3))) = 0 := by
  rw [← J.mul_c,← J.sub]
  have hb : OrdGe w.o (u.sinMode 3 3 + c Complex.I*u.cosMode 3 3) (w.o u.z) :=
    (w.mem.mp (w.return_mode (by decide) (by unfold TransportPairs.slot; decide :
      TransportPairs.slot 3 3))).mono w.pole.le
  obtain ⟨ha,hs⟩ := first_cubic w
  have hm {x : Ser} (a : ℂ) (hx : OrdGe w.o x (w.o u.z)) : OrdGe w.o (c a*x) (w.o u.z) := by
    simpa only [zero_add] using w.law.ge_mul (w.mem.mp (w.const a)) hx
  have hg := w.law.ge_sub (w.law.ge_sub (hm 216 hb) (hm 24 hs)) (hm (72*Complex.I) ha)
  have he := w.law.ge_mul (w.law.ge_pow (OrdGe.of_eq J.order) 6) hg
  rw [IntegerJet.H,pow_one,map_mul,map_ofNat,map_ofNat,map_ofNat] at he
  rw [EndPlace.index,lt_div_iff_of_neg w.pole] at hr
  apply J.high
  refine Higher.of_ge ?_ (show (↑(3:ℕ):ℚ)*J.ord < (↑(6:ℕ):ℚ)*J.ord+w.o u.z by
    norm_num [IntegerJet.ord]; linarith)
  convert he using 1
  ring

end QS.ClockCurve.Curve.Divergent
