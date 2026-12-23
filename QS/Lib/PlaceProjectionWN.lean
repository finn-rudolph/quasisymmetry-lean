module

public import QS.Lib.PlaceProjectionJac

/-! The normal component of W, modulo u². Use the coefficient keys of `PressureQuarticKeyChecks`
with unrestricted tables and inputs. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureQuartic

-- Kernel recursion through the sparse coefficient lists exceeds the default depth.
set_option maxRecDepth 1000000

theorem w_00 : keyChk (w 0) wn [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)] = true := by
  decide +kernel

theorem w_01 : keyChk (w 0) wn [(0, 4)] = true := by
  decide +kernel

theorem w_02 : keyChk (w 0) wn [(1, 3)] = true := by
  decide +kernel

theorem w_0 : keyChk (w 0) wn (keysU 1 4) = true :=
  keyChk_of_subset (K' := [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)] ++ ([(0, 4)] ++ [(1, 3)]))
    (by decide) (by rw [keyChk_append, keyChk_append, w_00, w_01, w_02]; rfl)

end QS.PressurePlace.Quartic
