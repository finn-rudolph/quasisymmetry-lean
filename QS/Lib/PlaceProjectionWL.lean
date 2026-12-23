module

public import QS.Lib.PlaceProjectionWN

/-! The binormal component of W, modulo u². Use the coefficient keys of `PressureQuarticKeyChecks`
with unrestricted tables and inputs. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureQuartic

-- Kernel recursion through the sparse coefficient lists exceeds the default depth.
set_option maxRecDepth 1000000

theorem w_10 : keyChk (w 1) wl [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)] = true := by
  decide +kernel

theorem w_11 : keyChk (w 1) wl [(0, 4)] = true := by
  decide +kernel

theorem w_12 : keyChk (w 1) wl [(1, 3)] = true := by
  decide +kernel

theorem w_1 : keyChk (w 1) wl (keysU 1 4) = true :=
  keyChk_of_subset (K' := [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)] ++ ([(0, 4)] ++ [(1, 3)]))
    (by decide) (by rw [keyChk_append, keyChk_append, w_10, w_11, w_12]; rfl)

end QS.PressurePlace.Quartic
