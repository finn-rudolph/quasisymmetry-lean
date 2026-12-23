module

public import QS.Lib.ClockMixedPoleRows
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! No fractional resonance at any depth on either mixed chart.
This extends the range used for the principal parts in
ClockCurveExclusionIndicial. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed

open ActiveClock Slice.Lift

noncomputable section

def Root (g : ℂ) := fastEq g = 0 ∨ linearEq g = 0

private theorem no_root {a b d s : ℚ} {g : ℂ}
    (h : (a:ℂ)*g^2+b*g+d = 0) (hd : ¬ IsSquare (b^2-4*a*d))
    (hs : a*(s^2-s)-12*d ≠ 0) : det g s ≠ 0 := by
  intro he
  let A := a*(16*s^2-40*s+30)-12*b
  let C := a*(s^2-s)-12*d
  have hc : (C : ℂ) ≠ 0 := by exact_mod_cast (show C ≠ 0 from hs)
  have ha : (A:ℂ)*g + C = 0 := by
    unfold det at he
    unfold A C
    push_cast
    linear_combination (a:ℂ)*he - 12*h
  have hn : (A:ℂ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_add] at ha
    exact hc ha
  have hg : g = ((-C/A : ℚ) : ℂ) := by
    push_cast
    apply (eq_div_iff hn).mpr
    linear_combination ha
  rw [hg] at h
  have hh : a*(-C/A)^2+b*(-C/A)+d = 0 := by exact_mod_cast h
  apply hd
  exact ⟨2*a*(-C/A)+b, by linear_combination -4*a*hh⟩

theorem Root.det_ne {g : ℂ} (h : Root g) (s : ℚ) : det g s ≠ 0 := by
  rcases h with hf | hl
  · refine no_root (a := 1228) (b := -172) (d := -3) ?_ (by decide +kernel) ?_
    · unfold fastEq at hf
      push_cast
      linear_combination hf
    · intro he
      have hh : ¬ IsSquare ((1228:ℚ)^2 - 48*1228*3) := by decide +kernel
      apply hh
      exact ⟨1228*(2*s-1),by linear_combination -4*1228*he⟩
  · refine no_root (a := 8497225) (b := 14984849) (d := 5666416) ?_ (by decide +kernel) ?_
    · unfold linearEq at hl
      push_cast
      exact hl
    · intro he
      have hh : ¬ IsSquare ((8497225:ℚ)^2 + 48*8497225*5666416) := by decide +kernel
      apply hh
      exact ⟨8497225*(2*s-1),by linear_combination -4*8497225*he⟩

end

end QS.ClockCurve.Curve.Mixed

public section

namespace QS.ClockCurve.Curve.Mixed

open ActiveClock Slice.Lift

variable {u : Curve} {w : EndPlace u} {r L t : ℂ}

theorem Root.kill (hr : Root u.g) (h : Expansion w r L t) (f : Gap w) {a b d l : ℂ}
    (hx : f.Has u.x (-Complex.I*u.n) l)
    (hp : f.Has u.P (Complex.I*u.n) a)
    (hy : f.Has (u.Y/u.k) t b)
    (hz : f.Has (u.z/u.k) (-u.n/(t*r)) d) : l = 0 ∧ a = 0 ∧ b = 0 ∧ d = 0 := by
  obtain rfl := hx.tilt hy hz
  obtain ⟨a₁,ha,ha'⟩ := hz.modes (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  obtain ⟨a₂,hb,hb'⟩ := hz.modes (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)
  obtain ⟨a₃,he,_⟩ := hz.modes (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 1)
  obtain ⟨a₄,hf,_⟩ := hz.modes (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3)
  let z : Frac.Args := ⟨⟨u,t,f.order,r,a₁,a₂,a₃,a₄⟩,a,b⟩
  have hi := Frac.Args.gapInput (v := z) (f := f) h.hk hz.inv_k rfl hx hp hy ha ha' hb hb' he hf
  have hh : Response u.n t a b f.order := z.gapRows h.spin rfl hi
  obtain ⟨h₁,h₂⟩ := hh.invert u.nn (by rw [h.spin]; exact hr.det_ne _)
  exact ⟨rfl,h₁,h₂,hp.z_zero hz h₁⟩

end QS.ClockCurve.Curve.Mixed

end
