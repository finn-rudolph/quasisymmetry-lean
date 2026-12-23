module

public import QS.Lib.ParticularPlaceInputs
public import QS.Lib.PressureInputRow3BF

/-! The cubic inputs used in the place classification. The subsequent modules check the unrestricted
rows against the coefficient tables without assuming `ParticularAlgebraicity`. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput Cert

noncomputable section

/-- B₀₃ alters just the v³ term in each correction before the free
coefficient is solved. The checks that follow compare complete tables. -/
def vCube : OTab := mulO B (cO (fullP.b 0 3)) (powO B vO 3)

def fullA : OTab := addO aL (mulO B (fullIns 3).ki vCube)

def fullB : OTab := subO bL (mulO B (mulO B (fullIns 3).k (fullIns 3).σ) vCube)

def before3 : TTab := ⟨addO x2L.N fullA, subO x2L.L fullB, subO x2L.T ttL⟩

end

end QS.PressurePlace.Rows
