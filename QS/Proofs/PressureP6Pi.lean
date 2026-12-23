module

public import QS.Defs.PressureFifthSlots
import QS.Lib.ConicOrbit
import QS.Lib.ConicType
import Mathlib.Algebra.Polynomial.Coeff

/-! The physical rows of `PressureRows` imply Π on every test subarc. The orbit
argument proves uniqueness even on an interval containing a turn. -/

namespace QS.Pressure

variable {d : PressureData} {J : Set ℝ}

/-- The zero function has only the zero expansion. -/
private theorem zero_expansion {F : ℝ → ℝ} {A ω : ℝ}
    (orbit : Conic.Orbit d J A ω) (hi : (d.kSq '' J).Infinite)
    (t : ConicExpansion d J ω F) (zero : ∀ l ∈ J, F l = 0) :
    t.p = 0 ∧ t.q = 0 := by
  apply orbit.independent hi
  intro l hl
  exact (t.holds l hl).symm.trans (by rw [zero l hl, mul_zero])

/-- Only Q₅, C₅₂ and C₅₃ are used. Existence of an expansion is unnecessary
here, since Π tests each representation supplied on the subarc. -/
public theorem P6.pi (h : P6 d J) : Pi d J := by
  intro S sub ne conn reg a A ω l₀ U V conic _ t
  have orbit := Conic.orbit reg (PressureData.hasConicOn_iff.mp conic).2
  have hi := orbit.infinite reg ne conn
  have hq := zero_expansion orbit hi t.q₅ (fun l hl => (h.2 l (sub hl)).2.2.2)
  have hc := zero_expansion orbit hi t.c₅₂ (fun l hl => (h.2 l (sub hl)).1)
  have hd := zero_expansion orbit hi t.c₅₃ (fun l hl => (h.2 l (sub hl)).2.1)
  simp [FifthSlots.H, FifthSlots.L, FifthSlots.B, hq.1, hc.1, hd.2]

end QS.Pressure
