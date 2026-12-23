module

public import QS.Proofs.FlatFrontierConcrete
public import QS.Proofs.FlatFrontierDegrees
import Mathlib.Tactic.Ring

/-! The homogeneous matrices in the chart. The s row has a factor t = 1/λ, so C A / t has a smooth
expression even at t = 0. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε)

noncomputable section

def cf (a : s.C) (z : Z) := s.rep a z.2

def rowY (z : Z) : RowU := ![z.1*s.cf s.g.α z,s.cf s.g.β z,s.cf s.g.ga z,0,0,0]

def rowU (z : Z) : RowU :=
  ![s.cf s.g.B z+z.1^2*s.cf s.g.py z,z.1*s.cf s.g.pd z,z.1*s.cf s.g.pu z,0,0,0]

def rowE (z : Z) : RowU :=
  ![z.1*(s.cf s.g.M z+z.1^2*s.cf s.p.EY z),
    s.cf (s.g.ga*s.g.B) z+z.1^2*s.cf s.p.ED z,
    s.cf s.g.J z+z.1^2*s.cf s.p.EU z,z.1*s.cf s.g.α z,
    s.cf (s.g.A*s.g.H) z,z.1^2*s.cf s.g.H z]

def rowS (z : Z) : RowU :=
  ![z.1*(s.cf s.p.YS z+z.1^2*s.cf s.p.SY z),s.cf s.p.Cd z+z.1^2*s.cf s.p.SD z,
    s.cf s.g.V1 z+z.1^2*s.cf s.p.SU z,z.1*s.cf (s.g.py*s.g.c) z,
    s.cf s.g.pu z,s.cf (s.g.δ*s.g.B) z+z.1^2*s.cf (s.g.py*s.g.δ) z]

def fast (z : Z) : MatU :=
  ![s.rowY z, ![0,0,0,1,0,0], s.rowU z, s.rowE z, z.1 • s.rowS z, 0]

def rest (z : Z) : RowU :=
  ![s.cf s.p.CY z+z.1^2*(s.cf s.p.KY1 z+z.1^2*s.cf s.p.KY0 z),
    z.1*(s.cf s.p.KD1 z+z.1^2*s.cf s.p.KD0 z),z.1*(s.cf s.p.KU1 z+z.1^2*s.cf s.p.KU0 z),
    s.cf s.g.CE z+z.1^2*s.cf s.p.KE0 z,z.1*s.cf s.p.KS0 z,
    z.1*(s.cf (s.g.M*s.g.δ) z+z.1^2*s.cf s.p.KH0 z)]

def slowRow (z : Z) : RowU :=
  ![z.1*s.cf s.g.A z*(s.cf (s.g.py*s.g.c*s.g.f*s.g.B) z+z.1^2*(s.cf s.p.WY1 z+z.1^2*s.cf s.p.WY0 z)),
    s.cf s.g.A z*(s.cf (s.g.V1*s.g.c*s.g.B) z+z.1^2*(s.cf s.p.WD1 z+z.1^2*s.cf s.p.WD0 z)),
    s.cf s.g.A z*(s.cf (s.p.Cd*s.g.f) z+z.1^2*(s.cf s.p.WU1 z+z.1^2*s.cf s.p.WU0 z)),
    z.1*s.cf s.g.A z*(s.cf (s.p.YS*s.g.c) z+z.1^2*s.cf s.p.WE0 z),
    s.cf s.g.A z*(s.cf (s.g.V1-s.g.m) z+z.1^2*s.cf s.p.WS0 z),
    z.1^2*(s.cf s.g.A z*(s.cf s.p.WH1 z+z.1^2*s.cf s.p.WH0 z)-s.cf s.g.m z)]

def basisS : RowU := ![0,0,0,0,1,0]

def system : Kernel where
  A := s.fast
  b := s.slowRow
  p := s.rep s.g.pu
  H := s.rep s.g.H
  C z := s.cf s.g.J z • basisS + z.1 • s.rest z
  cancel z := s.cf s.g.J z • s.rowS z + composeRow (s.rest z) (s.fast z)

theorem basisS_apply (v : Vec) : basisS ⬝ᵥ v = v 4 := by
  simp [basisS,dotProduct,Fin.sum_univ_succ]

theorem cancellation : Cancellation s.system ε := by
  intro t ht y hy
  funext j
  simp only [system,composeRow,add_dotProduct,smul_dotProduct,basisS_apply,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  change s.cf s.g.J _ * (t * s.rowS _ j) + _ = _
  ring

end
end QS.FrontierRows.Strip
