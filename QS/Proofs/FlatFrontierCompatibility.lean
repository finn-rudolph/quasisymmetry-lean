module

public import QS.Proofs.FlatFrontierFactored
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The compatibility equations `Rows.C` and `Rows.W` with unexpanded coefficients, so the two
leading cancellations can be seen directly. -/

@[expose] public section

namespace QS.FlatRows

variable {R : Type} [CommRing R] {g : Data R}

namespace Frame
variable (p : Frame g)

noncomputable section

def ky := p.X p.ay - p.T p.by' + p.ay*g.jy + p.ad*g.ly -
  p.bu*(g.B*g.D+g.py) - (g.ld+2*g.κ)*p.ay
def kd := p.X p.ad - p.T p.bd + p.ay*g.jd + p.ad*g.ld + p.au*g.c*g.B*g.D +
  g.α*p.bd - p.by'*g.β - p.bu*g.pd - (g.ld+2*g.κ)*p.ad
def ku := p.X p.au - p.T p.bu + p.ay*g.ju + p.ad*(g.f*g.D+g.lu) +
  g.α*p.bu - p.by'*g.ga - p.bu*g.pu - (g.ld+2*g.κ)*p.au
def ke := p.X g.α - p.T (g.ld+g.κ) + p.ay*g.c - p.bd - g.κ*g.α - g.m*g.D
def ks := p.X (g.A*g.H) + p.au - (g.ld+2*g.κ)*g.A*g.H
def kh := p.X g.H + p.ay*g.δ - (g.ld+2*g.κ)*g.H

def wy := p.X p.sy + p.sy*g.jy + p.sd*g.ly + g.py*g.c*p.by' - g.κ*p.sy
def wd := p.X p.sd + p.sy*g.jd + p.sd*g.ld + p.su*g.c*g.B*g.D + g.py*g.c*p.bd - g.κ*p.sd
def wu := p.X p.su + p.sy*g.ju + p.sd*(g.f*g.D+g.lu) + g.py*g.c*p.bu - g.κ*p.su
def we := p.X (g.py*g.c) + p.sy*g.c + g.py*g.c*(g.ld+g.κ) - g.κ*g.py*g.c
def ws := p.X g.pu + p.su - g.κ*g.pu - g.m*g.D
def wh := p.X (g.δ*g.B*g.D+g.py*g.δ) + p.sy*g.δ - g.κ*(g.δ*g.B*g.D+g.py*g.δ)

variable (z : State R)

def sourceC := p.X (p.sourceE z) - p.P (p.sourceX z) + p.ay*z.φ₃ + p.ad*z.φ₄ +
  g.α*p.sourceX z - p.by'*z.φ₁ - p.bu*z.φ₂ - (g.ld+2*g.κ)*p.sourceE z
def sourceW := p.X z.φh - g.κ*z.φh + g.A*(p.X (p.sourceS z) - g.κ*p.sourceS z +
  p.sy*z.φ₃ + p.sd*z.φ₄ + g.py*g.c*p.sourceX z)

end
end Frame

namespace Rows

variable {p : Frame g} {z : State R} (q : Rows p z)
include q

theorem C : g.H*z.w + (p.ky*z.y+p.kd*z.d+p.ku*z.u+p.ke*z.e+p.ks*z.s+p.kh*z.h) +
    p.sourceC z = 0 := by
  have he := sub_eq_zero.mpr (p.comm z.e)
  rw [q.E,q.cross] at he
  simp only [map_add,p.Xmul,p.Pmul] at he
  rw [q.Xy,q.Xd,q.Xu,q.cross,q.Py,q.Pd,q.Pu,q.E] at he
  rw [q.w]
  simp only [Frame.ky,Frame.kd,Frame.ku,Frame.ke,Frame.ks,Frame.kh,Frame.sourceC,Data.ga,
    map_add,p.Xmul]
  linear_combination he

theorem W : p.P z.w = g.pu*z.w+(g.δ*g.B*g.D+g.py*g.δ-g.bar)*z.r - g.m*g.D*z.h +
    g.A*(p.wy*z.y+p.wd*z.d+p.wu*z.u+p.we*z.e+p.ws*z.s+p.wh*z.h)+p.sourceW z := by
  have he := p.comm z.h
  have hs := p.comm z.s
  rw [q.Ph] at he
  rw [q.S] at hs
  simp only [map_add,p.Xmul] at hs
  rw [q.Xy,q.Xd,q.Xu,q.cross] at hs
  rw [q.w,map_add,p.Pmul,p.ta,q.r]
  simp only [Frame.wy,Frame.wd,Frame.wu,Frame.we,Frame.ws,Frame.wh,Frame.sourceW,map_add,p.Xmul]
  linear_combination -he - g.A * hs - p.X z.h * p.bar

end Rows
end QS.FlatRows
