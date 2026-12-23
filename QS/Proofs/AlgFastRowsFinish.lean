module

public import QS.Proofs.AlgFastRowsProjection
import QS.Proofs.AlgFastRowsFirst
import QS.Proofs.AlgFastRowsScalarChecks

/-! Order four forces the initial data. The two highest degree
identities of M at orders eight and fourteen then force the third
spin coefficient to be scalar, contradicting angularity. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open LaurentSeries Code.Low

variable {F : Type} [Field F] [Algebra ℂ F] {d : PressureData} {s : ℝ} {J : Set ℝ}

theorem exclusion (h : Chart d J s) (w : Frame d s F) (hr : Regular (w.expansion h).n)
    {O : Subalgebra ℂ F⸨X⸩} (ho : Angular O (w.U.coeff 1) (w.V.coeff 2) (w.U.coeff 3)) :
    False :=
  Bridge.excludes h w hr ho residual_checks scalarChecks

end QS.ParticularAlg.Fast.Rows
