module

public import QS.Proofs.FlatFrontierForces
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Each forcing propagates linearly in its own error class. No slope parameter occurs in these
combinations. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} {s : Strip d ε} {Ω : Zone} {a : ℝ}
    (hp : Positive Ω) {f : ℤ → s.C} (hf : s.Small Ω a f)

include hp hf

theorem Small.lin (c b : s.C) : s.Small Ω a (fun n => (c*s.iz n+b)*f n) := by
  apply (((hf.iz hp).left hp c).add hp (hf.left hp b)).convert
  intro n
  ring

theorem Small.quad (c b e : s.C) :
    s.Small Ω a (fun n => (c*s.iz n^2+b*s.iz n+e)*f n) := by
  apply ((((hf.iz hp).iz hp).left hp c).add hp (hf.lin hp b e)).convert
  intro n
  ring

omit hf

variable {v : s.Forces} (h : ∀ i, s.Small Ω a (fun n => v n i))

include h

theorem smallE : s.Small Ω a (fun n => s.eSrc n v) := by
  have ha := ((h 0).X hp).sub hp ((h 0).left hp (s.g.jy+s.g.κ))
  have hb := (ha.sub hp ((h 1).left hp s.g.ju)).add hp ((h 2).left hp s.g.α)
  have hc := (hb.sub hp ((h 2).P hp)).add hp ((h 3).left hp s.g.β)
  exact (hc.sub hp ((h 4).left hp s.g.δ)).left hp s.g.ci

theorem smallX : s.Small Ω a (fun n => s.xSrc n v) := by
  have ha := (((h 1).iz hp).left hp s.g.f).add hp ((h 0).left hp s.g.ly)
  apply ((ha.add hp ((h 1).left hp s.g.lu)).add hp ((h 3).P hp)).convert
  intro n
  simp only [xSrc,mul_assoc]

theorem smallS : s.Small Ω a (fun n => s.sSrc n v) := by
  have ha := ((h 2).lin hp s.g.B s.g.py).add hp ((h 3).left hp s.g.pd)
  exact (ha.add hp ((h 1).X hp)).sub hp ((h 1).left hp s.g.κ)

theorem smallC : s.Small Ω a (fun n => s.cSrc n v) := by
  have h₁ := ((smallE hp h).X hp).sub hp ((smallX hp h).P hp)
  have h₂ := (h₁.add hp ((h 2).lin hp s.g.M s.p.EY)).add hp
    ((h 3).lin hp (s.g.ga*s.g.B) s.p.ED)
  have h₃ := (h₂.add hp ((smallX hp h).left hp s.g.α)).sub hp
    ((h 0).quad hp (s.g.f*s.g.B) s.p.DY s.p.NY)
  exact (h₃.sub hp ((h 1).lin hp s.p.U2 s.p.NU)).sub hp
    ((smallE hp h).left hp (s.g.ld+2*s.g.κ))

theorem smallW : s.Small Ω a (fun n => s.wSrc n v) := by
  have h₁ := ((smallS hp h).X hp).sub hp ((smallS hp h).left hp s.g.κ)
  have h₂ := (h₁.add hp ((h 2).lin hp s.p.YS s.p.SY)).add hp ((h 3).lin hp s.p.Cd s.p.SD)
  have h₃ := h₂.add hp ((smallX hp h).left hp (s.g.py*s.g.c))
  exact (((h 4).X hp).sub hp ((h 4).left hp s.g.κ)).add hp (h₃.left hp s.g.A)

theorem smallU (j : Fin 6) : s.Small Ω a (fun n => s.uSrc n v j) := by
  fin_cases j
  · exact h 0
  · exact s.zero_small hp
  · exact h 1
  · exact smallE hp h
  · exact smallS hp h
  · exact h 4

end QS.FrontierRows.Strip
