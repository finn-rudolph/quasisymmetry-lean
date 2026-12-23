module

public import QS.Lib.IndependentClockExclusionJetRiccati
public import QS.Lib.IndependentClockExclusionJetRows
public import QS.Lib.IndependentClockExclusionJetDet
import Mathlib.Tactic.Ring

/-! Solve the indicial system in the quotient by scalar polynomials. -/

public section

namespace QS.ClockExclusion

open ActiveClock MomentField Site Parameter

theorem Parameter.Reg.unscale {u : Site} {t : Parameter u} {s : ℚ} {x : Ser}
    {d : ℂ} (h : t.Reg s (c d*x)) (hd : d ≠ 0) : t.Reg s x := by
  have hh := h.smul d⁻¹
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hd,map_one,one_mul] at hh

namespace Frame

variable {u : Site} {i : LinearSpin} {t : Frame u i} {s : ℚ} {a b g : Ser}

theorem Trial.eliminate (h : t.Trial s a b g) {A B G : ℂ}
    (he : t.toParameter.Reg s (c A*a+c B*b+c G*g)) :
    t.toParameter.Reg s (c (A+((s:ℂ)+1)*B)*a+c G*g) := by
  convert he.sub (h.riccati.smul B) using 1
  rw [map_add,map_mul]
  ring

theorem Trial.solve (h : t.Trial s a b g) (hi : i.stable) :
    t.toParameter.Reg s a ∧ t.toParameter.Reg s b ∧ t.toParameter.Reg s g := by
  have hn := t.det_ne hi h.step.pos h.step.upper
  have hq := h.eliminate h.radial
  have hc := h.eliminate h.angular
  have ha : t.toParameter.Reg s a := by
    apply Reg.unscale (d := det (t.κ^2) t.S s) _ hn
    convert (hq.smul (cg (t.κ^2) t.S (s:ℂ))).sub (hc.smul (qg t.S (s:ℂ))) using 1
    simp only [det,map_sub,map_mul,map_add]
    ring
  refine ⟨ha,?_,?_⟩
  · simpa only [sub_add_cancel] using h.riccati.add (ha.smul ((s:ℂ)+1))
  apply Reg.unscale (d := det (t.κ^2) t.S s) _ hn
  convert (hc.smul (qa (t.κ^2) t.S s+((s:ℂ)+1)*qb (t.κ^2) t.S s)).sub
    (hq.smul (ca (t.κ^2) t.S s+((s:ℂ)+1)*cb (t.κ^2) t.S s)) using 1
  simp only [det,map_sub,map_mul,map_add]
  ring

end Frame
end QS.ClockExclusion
