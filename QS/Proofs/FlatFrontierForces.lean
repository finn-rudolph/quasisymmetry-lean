module

public import QS.Proofs.FlatFrontierScaleConstraint
public import QS.Proofs.FlatFrontierStripError
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FinCases
/-! Linear dependence on the five forcings. The same calculation handles the reduced and the full
system. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) (n : ℤ)

abbrev Forces (s : Strip d ε) := ℤ → Fin 5 → s.C

noncomputable section

def measured : s.Forces := fun n => ![s.phi1 n,s.phi2 n,s.phi3 hG n,s.phi4 n,s.phih hG n]

def pure : s.Forces := fun n =>
  ![s.Q*s.sig hG n,-s.omega*s.sig hG n,0,s.halfF*s.sig hG n,s.drive hG*s.sig hG n]

variable (v : s.Forces)

def eSrc := s.g.ci*(s.X (v n 0) - (s.g.jy+s.g.κ)*v n 0 - s.g.ju*v n 1 + s.g.α*v n 2 -
  s.P n (v n 2) + s.g.β*v n 3 - s.g.δ*v n 4)

def xSrc := s.g.f*s.iz n*v n 1 + s.g.ly*v n 0 + s.g.lu*v n 1 + s.P n (v n 3)

def sSrc := (s.g.B*s.iz n+s.g.py)*v n 2 + s.g.pd*v n 3 + s.X (v n 1) - s.g.κ*v n 1

def cSrc := s.X (s.eSrc n v) - s.P n (s.xSrc n v) +
  (s.g.M*s.iz n+s.p.EY)*v n 2 + (s.g.ga*s.g.B*s.iz n+s.p.ED)*v n 3 +
  s.g.α*s.xSrc n v - (s.g.f*s.g.B*s.iz n^2+s.p.DY*s.iz n+s.p.NY)*v n 0 -
  (s.p.U2*s.iz n+s.p.NU)*v n 1 - (s.g.ld+2*s.g.κ)*s.eSrc n v

def wSrc := s.X (v n 4) - s.g.κ*v n 4 + s.g.A*(s.X (s.sSrc n v) - s.g.κ*s.sSrc n v +
  (s.p.YS*s.iz n+s.p.SY)*v n 2 + (s.p.Cd*s.iz n+s.p.SD)*v n 3 + s.g.py*s.g.c*s.xSrc n v)

def uSrc : Fin 6 → s.C := ![v n 0,0,v n 1,s.eSrc n v,s.sSrc n v,v n 4]

theorem measuredC : s.cSrc n (s.measured hG) = s.SC hG n := rfl
theorem measuredW : s.wSrc n (s.measured hG) = s.SW hG n := rfl
theorem measuredU : s.uSrc n (s.measured hG) = s.forcingU hG n := rfl

variable (b : s.Forces)

theorem eSrc_sub : s.eSrc n (v-b) = s.eSrc n v - s.eSrc n b := by
  simp only [eSrc,Pi.sub_apply,map_sub]
  ring

theorem xSrc_sub : s.xSrc n (v-b) = s.xSrc n v - s.xSrc n b := by
  simp only [xSrc,Pi.sub_apply,map_sub]
  ring

theorem sSrc_sub : s.sSrc n (v-b) = s.sSrc n v - s.sSrc n b := by
  simp only [sSrc,Pi.sub_apply,map_sub]
  ring

theorem cSrc_sub : s.cSrc n (v-b) = s.cSrc n v - s.cSrc n b := by
  simp only [cSrc,s.eSrc_sub,s.xSrc_sub,Pi.sub_apply,map_sub]
  ring

theorem uSrc_sub : s.uSrc n (v-b) = s.uSrc n v - s.uSrc n b := by
  funext j
  fin_cases j <;> first | rfl | exact (sub_self _).symm | exact s.eSrc_sub _ _ _ | exact s.sSrc_sub _ _ _

end
end QS.FrontierRows.Strip
