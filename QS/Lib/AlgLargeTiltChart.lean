module

public import QS.Lib.AlgLargeTiltFrame

/-! Scale by the tilt on either regular polar chart. K is the
curvature square and S is the unscaled angular acceleration. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

def chart {F : Type} [Field F] (X p T a b S K G : F) : Frame F :=
  ⟨p/X,T/X,a/X,b/X,S/X^2,K/G,X⁻¹,K⁻¹⟩

end
end QS.LargeTilt
