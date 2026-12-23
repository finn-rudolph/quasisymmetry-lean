module

public import QS.Lib.PlaceProjectionXl

/-! Products in the longitudinal correction, coefficient by coefficient.
Use the coefficient keys of `PressureQuarticKeyChecks` with unrestricted tables and inputs. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureQuartic

-- Kernel recursion through the sparse coefficient lists exceeds the default depth.
set_option maxRecDepth 1000000

theorem product_00 : eqvO (product 0 0) (productTable 0 0) = true := by
  decide +kernel

theorem product_01 : eqvO (product 0 1) (productTable 0 1) = true := by
  decide +kernel

theorem product_02 : eqvO (product 0 2) (productTable 0 2) = true := by
  decide +kernel

theorem product_03 : eqvO (product 0 3) (productTable 0 3) = true := by
  decide +kernel

theorem product_10 : eqvO (product 1 0) (productTable 1 0) = true := by
  decide +kernel

theorem product_11 : eqvO (product 1 1) (productTable 1 1) = true := by
  decide +kernel

theorem product_12 : eqvO (product 1 2) (productTable 1 2) = true := by
  decide +kernel

theorem product_13 : eqvO (product 1 3) (productTable 1 3) = true := by
  decide +kernel

theorem product_20 : eqvO (product 2 0) (productTable 2 0) = true := by
  decide +kernel

theorem product_21 : eqvO (product 2 1) (productTable 2 1) = true := by
  decide +kernel

theorem product_22 : eqvO (product 2 2) (productTable 2 2) = true := by
  decide +kernel

theorem product_23 : eqvO (product 2 3) (productTable 2 3) = true := by
  decide +kernel

end QS.PressurePlace.Quartic
