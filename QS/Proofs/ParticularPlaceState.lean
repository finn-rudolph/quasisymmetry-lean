module

public import QS.Lib.ParticularPlaceNull

/-! Hypotheses shared by the local and global coefficient tests in `ParticularPlaces`. -/

@[expose] public section

namespace QS.PressurePlace

/-- The non-null case of the moving germ problem. -/
structure Orbit (d : PressureData) (U : Set ℝ) (s : ℝ) : Prop where
  conn : IsPreconnected U
  reg : d.RegularOn U
  moves : d.MovesOn U
  part : d.ParticularThrough U 3
  rows : Pressure.P5 d U
  analytic : d.AnalyticOn U
  mem : s ∈ U
  alg : d.LowerAlgebraicAt s
  nonzero : d.coord s 2 ^ 2 + d.coord s 3 ^ 2 ≠ 0

namespace Orbit

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)

include a

theorem curve : Curve (d.germField s) (d.coord s 0) :=
  germ_curve a.conn a.reg a.moves a.analytic a.mem a.alg

theorem motion : Motion a.curve (d.profiles.n : ℂ) (d.germX s) (d.coord s 2) (d.coord s 3) :=
  germ_motion_rates a.reg a.mem a.rows.1.1 a.curve

theorem q : Rows.QIdentity a.curve d.profiles (d.germX s) (d.coord s 2) (d.coord s 3) :=
  Rows.q_germ a.reg a.part a.rows.1 a.mem a.curve

end Orbit

end QS.PressurePlace
