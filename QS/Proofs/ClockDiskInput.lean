module

public import QS.Lib.ClockDiskInput
import QS.Lib.ClockDiskInputLong
import QS.Lib.ClockDiskInputJac
import QS.Lib.ClockDiskInputCompare

/-! Shared unrestricted fourth-degree input for `ParticularPlaces` and the clock conics.
The three kernel checks are separate from the application. The polynomial
`row42` is produced by gen/clock_disk_input.py on the 48 variables
of PlaceProjectionInputs. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput

variable {d : PressureData} {J : Set ℝ}

/-- The whole fourth-degree triple before the free displacement. -/
theorem before_full (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepT (expanded d) J B (Pressure.beforeFree d 4 (Pressure.shape d 3)) F :=
  before_of_checks checked_long checked_jac h hR

/-- At every regular point with the rates valid on its open set, the
integer jet evaluates to 120 times the original second quartic column. -/
theorem c42_identity (h : d.RegularOn J) (hR : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    val (expanded d) l row42 = 120 * Pressure.C d 4 2 l :=
  c42_of_checks checked_long checked_jac checked_curl h hR hl

end QS.PressurePlace.Quartic
