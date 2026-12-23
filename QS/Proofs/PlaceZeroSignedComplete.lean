module

public import QS.Proofs.PlaceZeroSignedQuarticCheck
public import QS.Proofs.PlaceZeroSignedQuarticApply
public import QS.Proofs.ClockDiskInput

/-! Use C₄₂ only on the surviving opposite-sign candidate. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero

open scoped LaurentSeries WithZero
open Cert Rows Face QS.PressurePlace.SignedZero.Quartic

noncomputable section

variable {d : PressureData} {U : Set ℝ} {s : ℝ} {v : Valuation (d.germField s) ℤᵐ⁰}

theorem exceptional (a : Orbit d U s) (hv : IsPlace v) (hk : v (d.coord s 0) < 1)
    {J A : ℂ} {R q : d.germField s} (hp : R + q = d.coord s 2)
    (hq : q + q = d.coord s 2 - algebraMap ℂ (d.germField s) J * d.coord s 3)
    (ex : Exceptional a.curve v (constants d s) J (d.germX s) R q A) : False := by
  have hr := PressureRowModel.ratesOn_of_riccatiOn a.reg a.rows.1.1
  exact exceptional_of_checks (fun _ hl => QS.PressurePlace.Quartic.c42_identity a.reg hr hl)
    exceptional_check a hv hk hp hq ex

end

end QS.PressurePlace.SignedZero
