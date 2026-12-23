module

public import QS.Proofs.FlatFrontierDriving
import Mathlib.Tactic.Ring

/-! Evaluate the forcing terms with just the pure source. Keep Pσ and P²σ explicit until
restricting to a matching slope. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) (n : ℤ)

noncomputable section

def principalE := s.g.ci*s.Q
def lowerE := s.g.ci*(s.X s.Q-(s.g.jy+s.g.κ)*s.Q+s.g.ju*s.omega+
  s.g.β*s.halfF-s.g.δ*s.drive hG)
def lowerS := s.g.pd*s.halfF-s.X s.omega+s.g.κ*s.omega
def principalX := -s.g.f*s.omega
def lowerX := s.g.ly*s.Q-s.g.lu*s.omega+s.T s.halfF

def lowerX1 := s.X s.principalE+s.lowerE hG-(s.g.ld+2*s.g.κ)*s.principalE
def lowerP1 := -s.T s.halfF-s.lowerX+s.g.α*s.halfF
def lowerD1 := -s.T s.principalX+s.g.ga*s.g.B*s.halfF+s.g.α*s.principalX-
  s.p.DY*s.Q+s.p.U2*s.omega
def lower0 := s.X (s.lowerE hG)-s.T s.lowerX+s.p.ED*s.halfF+s.g.α*s.lowerX-
  s.p.NY*s.Q+s.p.NU*s.omega-(s.g.ld+2*s.g.κ)*s.lowerE hG

theorem Pmul (a b : s.C) : s.P n (a*b) = s.T a*b + a*s.P n b :=
  (s.geo n).frame.Pmul _ _

theorem pureE : s.eSrc n (s.pure hG) = s.principalE*s.X (s.sig hG n)+s.lowerE hG*s.sig hG n := by
  simp [eSrc,pure,principalE,lowerE,s.Xmul]
  ring

theorem pureS : s.sSrc n (s.pure hG) = -s.omega*s.X (s.sig hG n)+s.lowerS*s.sig hG n := by
  simp [sSrc,pure,lowerS,s.Xmul]
  ring

theorem pureX : s.xSrc n (s.pure hG) =
    s.principalX*s.iz n*s.sig hG n+s.halfF*s.P n (s.sig hG n)+s.lowerX*s.sig hG n := by
  simp [xSrc,pure,principalX,lowerX,s.Pmul]
  ring

theorem pureC :
    let f := s.sig hG n
    s.cSrc n (s.pure hG) =
      s.principalE*s.X (s.X f)+s.lowerX1 hG*s.X f+s.lowerP1*s.P n f+
      s.lowerD1*s.iz n*f+s.lower0 hG*f -
      s.principalX*s.iz n*s.P n f - s.halfF*s.P n (s.P n f) - s.g.f*s.g.B*s.Q*s.iz n^2*f := by
  dsimp only
  rw [cSrc,s.pureE,s.pureX]
  have ht : s.T (s.iz n) = 0 := s.Tconst _
  simp only [map_add,s.Xmul,s.Pmul,s.Tmul,ht,lowerX1,lowerP1,lowerD1,lower0]
  simp [pure]
  ring

end
end QS.FrontierRows.Strip
