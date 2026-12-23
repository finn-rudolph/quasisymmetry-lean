module

public import QS.Lib.PlaceProjectionLong

/-! The three minors in the Jacobian through degree three, modulo u³.
Use the coefficient keys of `PressureQuarticKeyChecks` with unrestricted tables and inputs. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureQuartic

-- Kernel recursion through the sparse coefficient lists exceeds the default depth.
set_option maxRecDepth 1000000

theorem minor_0 : keyChk (minor 0) (minorTable 0) (keysU 2 3) = true := by
  decide +kernel

theorem minor_1 : keyChk (minor 1) (minorTable 1) (keysU 2 3) = true := by
  decide +kernel

theorem minor_20 : keyChk (minor 2) (minorTable 2) [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] = true := by
  decide +kernel

theorem minor_21 : keyChk (minor 2) (minorTable 2) [(1, 2)] = true := by
  decide +kernel

theorem minor_22 : keyChk (minor 2) (minorTable 2) [(2, 1)] = true := by
  decide +kernel

theorem minor_2 : keyChk (minor 2) (minorTable 2) (keysU 2 3) = true :=
  keyChk_of_subset (K' := [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] ++ ([(1, 2)] ++ [(2, 1)]))
    (by decide) (by rw [keyChk_append, keyChk_append, minor_20, minor_21, minor_22]; rfl)

end QS.PressurePlace.Quartic
