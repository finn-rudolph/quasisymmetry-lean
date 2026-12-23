module

public import QS.Proofs.FlatFrontierRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Factored equations for `Rows.E`, `Rows.cross` and `Rows.S`. Keep the coefficients of
D separate for the degree count. -/

@[expose] public section

namespace QS.FlatRows

variable {R : Type} [CommRing R] {g : Data R}

namespace Frame
variable (p : Frame g)

noncomputable section

def EY := g.ci * (p.X g.α + g.β*g.ly - p.T g.jy - g.ju*g.py - g.κ*g.α)
def ED := g.ci * (p.X g.β + g.α*g.jd + g.β*g.ld - g.jy*g.β - p.T g.jd - g.ju*g.pd - g.κ*g.β)
def EU := g.ci * (p.X g.ga + g.α*g.ju + g.β*g.lu - g.jy*g.ga - p.T g.ju - g.ju*g.pu - g.κ*g.ga)

def DY (_p : Frame g) := g.f*g.py + g.lu*g.B
def NY := p.T g.ly + g.ly*g.α + g.lu*g.py
def ND := p.T g.ld + g.ly*g.β + g.lu*g.pd
def NU := p.T g.lu + g.ly*g.ga + g.lu*g.pu

def YS := g.B*g.jy + p.X g.B - g.κ*g.B
def SY := p.X g.py + g.py*g.jy + g.pd*g.ly - g.κ*g.py
def SD := p.X g.pd + g.py*g.jd + g.pd*g.ld - g.κ*g.pd
def SU := p.X g.pu + g.py*g.ju + g.pd*g.lu - g.κ*g.pu

def ay := g.M*g.D + p.EY
def ad := g.ga*g.B*g.D + p.ED
def au := g.J*g.D + p.EU
def by' := g.f*g.B*g.D^2 + p.DY*g.D + p.NY
def bd := g.U1*g.D + p.ND
def bu := p.U2*g.D + p.NU
def sy := p.YS*g.D + p.SY
def sd := p.Cd*g.D + p.SD
def su := g.V1*g.D + p.SU

variable (z : State R)

def sourceE := g.ci * (p.X z.φ₁ - (g.jy+g.κ)*z.φ₁ - g.ju*z.φ₂ + g.α*z.φ₃ -
  p.P z.φ₃ + g.β*z.φ₄ - g.δ*z.φh)
def sourceX := g.f*g.D*z.φ₂ + g.ly*z.φ₁ + g.lu*z.φ₂ + p.P z.φ₄
def sourceS := (g.B*g.D+g.py)*z.φ₃ + g.pd*z.φ₄ + p.X z.φ₂ - g.κ*z.φ₂

end
end Frame

namespace Rows

variable {p : Frame g} {z : State R} (q : Rows p z)
include q

theorem E : p.P z.e = p.ay*z.y+p.ad*z.d+p.au*z.u+g.α*z.e+g.A*g.H*z.s+g.H*z.h+p.sourceE z := by
  rw [← mul_one (p.P z.e),← p.inv,← mul_assoc,mul_comm (p.P z.e),q.cPe]
  simp only [Frame.ay,Frame.ad,Frame.au,Frame.sourceE,Frame.EY,Frame.ED,Frame.EU,
    Data.J,Data.M,Data.ga,p.Xmul]
  linear_combination (g.H*z.h + g.α*z.e + g.A*g.H*z.s + g.A*g.B*g.D*g.H*g.c*z.d)*p.inv

theorem cross : p.X z.e =
    p.by'*z.y+p.bd*z.d+p.bu*z.u+(g.ld+g.κ)*z.e+p.sourceX z := by
  rw [q.Xe]
  simp only [Frame.by',Frame.bd,Frame.bu,Frame.sourceX,Frame.DY,Frame.NY,Frame.ND,Frame.NU,
    Data.U1,Frame.U2,Data.ga]
  ring

theorem S : p.P z.s = p.sy*z.y+p.sd*z.d+p.su*z.u+g.py*g.c*z.e+g.pu*z.s+
    (g.δ*g.B*g.D+g.py*g.δ)*z.h+p.sourceS z := by
  rw [q.Ps]
  simp only [Frame.sy,Frame.sd,Frame.su,Frame.sourceS,Frame.YS,Frame.SY,Frame.SD,Frame.SU,
    Data.V1,Frame.Cd,p.Tmul,p.jd]
  ring

end Rows
end QS.FlatRows
