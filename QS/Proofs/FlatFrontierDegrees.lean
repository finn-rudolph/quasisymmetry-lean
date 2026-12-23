module

public import QS.Proofs.FlatFrontierCompatibility
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Separate the coefficients of D. Only the leading d coefficient in the constraint requires the
unit identity. -/

@[expose] public section

namespace QS.FlatRows.Frame

variable {R : Type} [CommRing R] {g : Data R} (p : Frame g)

noncomputable section

def KY1 := p.X g.M - p.T p.DY + g.M*g.jy + g.ga*g.B*g.ly -
  p.U2*g.py - p.NU*g.B - (g.ld+2*g.κ)*g.M
def KY0 := p.X p.EY - p.T p.NY + p.EY*g.jy + p.ED*g.ly - p.NU*g.py - (g.ld+2*g.κ)*p.EY

def KD1 := p.X (g.ga*g.B) - p.T g.U1 + g.M*g.jd + g.ga*g.B*g.ld + p.EU*g.c*g.B +
  g.α*g.U1 - p.DY*g.β - p.U2*g.pd - (g.ld+2*g.κ)*g.ga*g.B
def KD0 := p.X p.ED - p.T p.ND + p.EY*g.jd + p.ED*g.ld +
  g.α*p.ND - p.NY*g.β - p.NU*g.pd - (g.ld+2*g.κ)*p.ED

def KU1 := p.X g.J - p.T p.U2 + g.M*g.ju + p.ED*g.f + g.ga*g.B*g.lu +
  g.α*p.U2 - p.DY*g.ga - p.U2*g.pu - (g.ld+2*g.κ)*g.J
def KU0 := p.X p.EU - p.T p.NU + p.EY*g.ju + p.ED*g.lu +
  g.α*p.NU - p.NY*g.ga - p.NU*g.pu - (g.ld+2*g.κ)*p.EU
def KE0 := p.X g.α - p.T (g.ld+g.κ) + p.EY*g.c - p.ND - g.κ*g.α
def KS0 := p.X (g.A*g.H) + p.EU - (g.ld+2*g.κ)*g.A*g.H
def KH0 := p.X g.H + p.EY*g.δ - (g.ld+2*g.κ)*g.H

def WY1 := p.X p.YS + p.YS*g.jy + p.Cd*g.ly + g.py*g.c*p.DY - g.κ*p.YS
def WY0 := p.X p.SY + p.SY*g.jy + p.SD*g.ly + g.py*g.c*p.NY - g.κ*p.SY
def WD1 := p.X p.Cd + p.YS*g.jd + p.Cd*g.ld + p.SU*g.c*g.B + g.py*g.c*g.U1 - g.κ*p.Cd
def WD0 := p.X p.SD + p.SY*g.jd + p.SD*g.ld + g.py*g.c*p.ND - g.κ*p.SD
def WU1 := p.X g.V1 + p.YS*g.ju + p.Cd*g.lu + p.SD*g.f + g.py*g.c*p.U2 - g.κ*g.V1
def WU0 := p.X p.SU + p.SY*g.ju + p.SD*g.lu + g.py*g.c*p.NU - g.κ*p.SU
def WE0 := p.X (g.py*g.c) + p.SY*g.c + g.py*g.c*(g.ld+g.κ) - g.κ*g.py*g.c
def WS0 := p.X g.pu + p.SU - g.κ*g.pu
def WH1 := p.X (g.δ*g.B) + p.YS*g.δ - g.κ*g.δ*g.B
def WH0 := p.X (g.py*g.δ) + p.SY*g.δ - g.κ*g.py*g.δ

end

theorem ky_eq : p.ky = p.CY*g.D^2 + p.KY1*g.D + p.KY0 := by
  simp only [ky,CY,KY1,KY0,ay,ad,by',bu,sq,map_add,p.Xmul,p.Tmul,p.XD,p.TD]
  ring

theorem kd_eq : p.kd = p.KD1*g.D + p.KD0 := by
  simp only [kd,KD1,KD0,ay,ad,au,by',bd,bu,map_add,p.Xmul,p.Tmul,p.XD,p.TD,Data.J]
  linear_combination g.β * g.f * g.B * g.D^2 * p.inv

theorem ku_eq : p.ku = p.KU1*g.D + p.KU0 := by
  simp only [ku,KU1,KU0,ay,ad,au,by',bu,map_add,p.Xmul,p.Tmul,p.XD,p.TD]
  ring

theorem ke_eq : p.ke = g.CE*g.D + p.KE0 := by
  simp only [ke,KE0,Data.CE,ay,bd]
  ring

theorem ks_eq : p.ks = g.J*g.D + p.KS0 := by
  simp only [ks,KS0,au]
  ring

theorem kh_eq : p.kh = g.M*g.δ*g.D + p.KH0 := by
  simp only [kh,KH0,ay]
  ring

theorem wy_eq : p.wy = g.py*g.c*g.f*g.B*g.D^2 + p.WY1*g.D + p.WY0 := by
  simp only [wy,WY1,WY0,sy,sd,by',map_add,p.Xmul,p.XD]
  ring

theorem wd_eq : p.wd = g.V1*g.c*g.B*g.D^2 + p.WD1*g.D + p.WD0 := by
  simp only [wd,WD1,WD0,sy,sd,su,bd,map_add,p.Xmul,p.XD]
  ring

theorem wu_eq : p.wu = p.Cd*g.f*g.D^2 + p.WU1*g.D + p.WU0 := by
  simp only [wu,WU1,WU0,sy,sd,su,bu,map_add,p.Xmul,p.XD]
  ring

theorem we_eq : p.we = p.YS*g.c*g.D + p.WE0 := by
  simp only [we,WE0,sy]
  ring

theorem ws_eq : p.ws = (g.V1-g.m)*g.D + p.WS0 := by
  simp only [ws,WS0,su]
  ring

theorem wh_eq : p.wh = p.WH1*g.D + p.WH0 := by
  simp only [wh,WH1,WH0,sy,map_add,p.Xmul,p.XD]
  ring

end QS.FlatRows.Frame
