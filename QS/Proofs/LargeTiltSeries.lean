module

public import QS.Lib.AlgLargeTiltFrame
import QS.Lib.LargeTiltSeriesClassify
import QS.Data.LargeTiltSeries

/-!
Large tilt at the origin for `TransverseKernelRigidity` and `ParticularAlgebraicity`. Both
chart applications use this same theorem over arbitrary extension fields of ℂ.
-/

namespace QS.LargeTilt

/-- Pressure comparison on an Euler arc. The checked pressure equations through index
22 determine all resonant slots. Their model arcs are unique to every
order. See `QS.Data.LargeTiltSeries` for the integer multipliers. -/
public theorem classification : Classification :=
  Series.classification_of Series.Data.verified Series.Data.tests

end QS.LargeTilt
