module

public import QS.Proofs.FlatFrontierActual

import Mathlib.Tactic.Abel
/-! Evaluate the factored identities of `FlatRows` in the chart. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) (n : ℤ)

noncomputable section

def SE := (s.geo n).frame.sourceE (s.state hG n)
def SX := (s.geo n).frame.sourceX (s.state hG n)
def SS := (s.geo n).frame.sourceS (s.state hG n)
def SC := (s.geo n).frame.sourceC (s.state hG n)
def SW := (s.geo n).frame.sourceW (s.state hG n)

def homogeneousE :=
  (s.g.M*s.iz n+s.p.EY)*s.y0 n+(s.g.ga*s.g.B*s.iz n+s.p.ED)*s.d0 n+
  (s.g.J*s.iz n+s.p.EU)*s.u0 n+s.g.α*s.e0 n+
  s.g.A*s.g.H*s.s0 n+s.g.H*s.h0 hG n

def homogeneousS :=
  (s.p.YS*s.iz n+s.p.SY)*s.y0 n+(s.p.Cd*s.iz n+s.p.SD)*s.d0 n+
  (s.g.V1*s.iz n+s.p.SU)*s.u0 n+s.g.py*s.g.c*s.e0 n+s.g.pu*s.s0 n+
  (s.g.δ*s.g.B*s.iz n+s.g.py*s.g.δ)*s.h0 hG n

def constraint :=
  (s.p.CY*s.iz n^2+s.p.KY1*s.iz n+s.p.KY0)*s.y0 n+
  (s.p.KD1*s.iz n+s.p.KD0)*s.d0 n+(s.p.KU1*s.iz n+s.p.KU0)*s.u0 n+
  (s.g.CE*s.iz n+s.p.KE0)*s.e0 n+(s.g.J*s.iz n+s.p.KS0)*s.s0 n+
  (s.g.M*s.g.δ*s.iz n+s.p.KH0)*s.h0 hG n

def homogeneousW :=
  s.g.A*((s.g.py*s.g.c*s.g.f*s.g.B*s.iz n^2+s.p.WY1*s.iz n+s.p.WY0)*s.y0 n +
  (s.g.V1*s.g.c*s.g.B*s.iz n^2+s.p.WD1*s.iz n+s.p.WD0)*s.d0 n+
  (s.p.Cd*s.g.f*s.iz n^2+s.p.WU1*s.iz n+s.p.WU0)*s.u0 n+
  (s.p.YS*s.g.c*s.iz n+s.p.WE0)*s.e0 n+
  ((s.g.V1-s.g.m)*s.iz n+s.p.WS0)*s.s0 n+(s.p.WH1*s.iz n+s.p.WH0)*s.h0 hG n)-
  s.g.m*s.iz n*s.h0 hG n

def forceW :=
  (s.g.δ*s.g.B*s.iz n+s.g.py*s.g.δ-s.g.bar)*s.r0 hG n+s.SW hG n

theorem E : s.P n (s.e0 n) = s.homogeneousE hG n + s.SE hG n := (s.rows hG n).E

theorem S : s.P n (s.s0 n) = s.homogeneousS hG n + s.SS hG n := (s.rows hG n).S

theorem C_eq : s.g.H*s.w0 hG n+s.constraint hG n+s.SC hG n = 0 := by
  have he := (s.rows hG n).C
  rw [Frame.ky_eq,Frame.kd_eq,Frame.ku_eq,Frame.ke_eq,Frame.ks_eq,Frame.kh_eq] at he
  simp only [constraint,SC,g,p,Frame.CY,Frame.U2,Frame.KY1,Frame.KY0,Frame.KD1,Frame.KD0,Frame.KU1,
    Frame.KU0,Frame.KE0,Frame.KS0,Frame.KH0,Frame.DY,Frame.NY,Frame.ND,Frame.NU,Frame.EY,
    Frame.ED,Frame.EU,Data.J,Data.ga,Data.M,Data.U1,Data.CE,Concrete.frame,Concrete.data,Concrete.ell,Concrete.L,Concrete.ω,Concrete.η,geo,state] at he ⊢
  exact he

theorem W : s.P n (s.w0 hG n) = s.g.pu*s.w0 hG n+s.homogeneousW hG n+s.forceW hG n := by
  have he := (s.rows hG n).W
  rw [Frame.wy_eq,Frame.wd_eq,Frame.wu_eq,Frame.we_eq,Frame.ws_eq,Frame.wh_eq] at he
  unfold homogeneousW forceW
  simp only [SW,P,g,p,Frame.Cd,Frame.U2,Frame.YS,Frame.WY1,Frame.WY0,Frame.WD1,Frame.WD0,Frame.WU1,
    Frame.WU0,Frame.WE0,Frame.WS0,Frame.WH1,Frame.WH0,Frame.DY,Frame.NY,Frame.ND,Frame.NU,
    Frame.SY,Frame.SD,Frame.SU,Data.V1,Data.ga,Data.U1,Concrete.frame,Concrete.data,Concrete.ell,Concrete.L,Concrete.ω,Concrete.η,geo,state] at he ⊢
  exact he.trans ((show ∀ a b c e f : s.C, a+b-c+e+f = a+(e-c)+(b+f) by
    intros; abel) _ _ _ _ _)

end
end QS.FrontierRows.Strip
