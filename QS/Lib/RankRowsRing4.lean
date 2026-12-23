module

public import QS.Lib.RankRowsRing3
public import QS.Lib.RankRowsShape4

/-! **The jets of `f₃`** as generators of `smooth J` (`gG n = δⁿ f₃`), for the rows of degree four
of `RankOneDisk` with `b = 0` (`RankMixedQuartic`). -/

@[expose] public section

namespace QS.RankRows

open QS.Pressure QS.RankOne QS.PressureRowModel QS.RankDisk

noncomputable section

variable {d : Data} {J : Set ℝ}

def gf3 (d : Data) (J : Set ℝ) : smooth J := lift J (d.f 3)

def gG (d : Data) (hJ : IsOpen J) (n : ℕ) : smooth J := (δ hJ)^[n] (gf3 d J)

theorem δ_gG (hJ : IsOpen J) (n : ℕ) : δ hJ (gG d hJ n) = gG d hJ (n + 1) := by
  simp only [gG, Function.iterate_succ_apply']

section regular

variable (hreg : d.RegularOn J)
include hreg

theorem rep_f3 (hb : d.c.b = 0) : RankDisk.Rep (gf3 d J) (d.f 3) :=
  ev_lift (hreg.free hb 3 (by norm_num) (by norm_num))

theorem ev_gG0 (hb : d.c.b = 0) (x : J) : ev x (gG d hreg.isOpen 0) = d.f 3 x := rep_f3 hreg hb x

theorem ev_gG1 (hb : d.c.b = 0) (x : J) : ev x (gG d hreg.isOpen 1) = deriv (d.f 3) x :=
  RankDisk.Rep.deriv hreg.isOpen (rep_f3 hreg hb) x

end regular

end

end QS.RankRows
