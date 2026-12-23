module

public import QS.Proofs.PlaceMixtureBoundFit

/-! The three diagonal entries of the bounded indicial system. Exponents in 1/K double in the
coordinate 1/k since K = k². No restriction on the spin value. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Taylor.Bounded

open Formula Cert Face Rows

noncomputable section

def param (i : ℕ) := if i = 26 then c 0 else if i = 27 then x 25 else I.param i

def sym (X V U : Formula) : Triple J :=
  let n := mul (x 19) (x 2)
  ⟨⟨n,c 0,c 0,X⟩,⟨mul (x 4) n,c 0,c 0,V⟩,⟨x 5,c 0,c 0,U⟩⟩

def triX := sym (x 10) (x 11) (x 13)
def triV := sym (c 0) (x 11) (x 13)
def triU := sym (c 0) (c 0) (x 13)
def mods := [Rule.mk 4 1 (-1) 2 8,Rule.mk 19 2 (-1) 1 8]

def diag (n i : ℕ) :=
  mul (mul (x 19) (x 2)) (mul (subF (x 8) (c n)) (x i))

def lastDiag := mul (sqF (mul (x 2) (x 8))) (x 13)

theorem q_bound : Spec.goodRow weightB 2 rowQ = true := by decide +kernel
theorem c_bound : Spec.goodRow weightB 2 rowC = true := by decide +kernel
theorem m_bound : Spec.goodRow weightB 2 cleanM = true := by decide +kernel

theorem r_ok : Rule.check mods (subF (sc 2 (ric triX param).d) (diag 4 10)) = true := by
  decide +kernel
theorem q_ok : Rule.check mods (subF (sc 1 ((model triV param).row 2 rowQ))
    (diag 6 11)) = true := by decide +kernel
theorem c_ok : Rule.check mods (subF (sc 2 ((model triU param).row 2 rowC))
    (sc 3 lastDiag)) = true := by decide +kernel

end
end QS.PressurePlace.LiftJet.Line.Taylor.Bounded
