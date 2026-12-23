module

public import QS.Lib.AlgLargeTiltFrame

/-! The second equilibrium of H2 and its angular arc. -/

@[expose] public section

namespace QS.LargeTilt

open PowerSeries

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

structure Equations (p : Frame (PowerSeries K)) (d h : K) (w : PowerSeries K) : Prop where
  c : p.c = 0
  l : p.l = 0
  pole : w = 0 ∨ p.y = 0 ∨ p.u^2+p.v^2 = 0
  du : law p.u ((p.a-1)*p.u-p.b*p.v) 1
  dv : law p.v ((p.a-1)*p.v+p.b*p.u) 1
  da : law p.a (p.radial (C d)) 8
  db : law p.b (p.s-p.b) 1
  ds : law p.s (p.spin (C d)) 32
  dy : law p.y (2*(p.u-1-p.a)*p.y) 1
  dw : law w ((4*p.u-5-2*p.a)*w) 1
  row : p.pressure (C d) (C h) w = 0

def Moves (p : Frame (PowerSeries K)) : Prop :=
  ∃ x ∈ p.coords, ∃ n : ℕ, 0 < n ∧ coeff n x ≠ 0

structure Edge (p : Frame (PowerSeries K)) (j d : K) (w B : PowerSeries K) : Prop where
  u : p.u = 0
  v : p.v = 0
  a : p.a = -1
  b : p.b = C j * (-1-2*B)
  s : p.s = C j * (-1+B)
  y : C d * p.y = -12
  pressure : w = -32*B^2

def EdgeClassification : Prop :=
  ∀ {K : Type} [Field K] [Algebra ℂ K] (p : Frame (PowerSeries K))
    (d h j : ℂ) (w : PowerSeries K),
    j^2 = -1 → d ≠ 0 →
    Equations p (algebraMap ℂ K d) (algebraMap ℂ K h) w →
    coeff 0 p.u = 0 → coeff 0 p.v = 0 → coeff 0 p.a = -1 →
    coeff 0 p.b = -algebraMap ℂ K j → coeff 0 p.s = -algebraMap ℂ K j →
    algebraMap ℂ K d * coeff 0 p.y = -12 → coeff 0 w = 0 →
    ∃ B, Edge p (algebraMap ℂ K j) (algebraMap ℂ K d) w B

end
end QS.LargeTilt
