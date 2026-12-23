module

public import QS.Lib.ClockRationalProjectionNormalize
public import QS.Data.ClockRationalProjectionWindows

/-! Direct identities from the packed inputs of Q,C,M. The expected
numerators are emitted by gen/clock_rational_projection.py, windows().
They already include the common profile substitutions. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection

open ActiveClock Packed

noncomputable section

def qTest := (Q 5).ok &&
  check (norm [] (takePower 2 (Q 5))) (raw Tables.Q2) &&
  check (norm [] (takePower 3 (Q 5))) (raw Tables.Q3) &&
  check (norm [] (takePower 4 (Q 5))) (raw Tables.Q4)

def cTest := C.ok &&
  check (norm [] (takePower 2 C)) (raw Tables.C2) &&
  check (norm [] (takePower 3 C)) (raw Tables.C3)

def mTest := M.ok &&
  check (norm [] (takePower 2 M)) (raw Tables.M2) &&
  check (norm [] (takePower 3 M)) (raw Tables.M3) &&
  check (norm [] (takePower 4 M)) (raw Tables.M4)

-- Full integer jet substitutions and collection of every required coefficient.
set_option maxHeartbeats 8000000 in
theorem windowQ : qTest = true := by decide +kernel

-- The two C coefficients include all 269 source monomials.
set_option maxHeartbeats 8000000 in
theorem windowC : cTest = true := by decide +kernel

-- The three M coefficients include all 881 source monomials.
set_option maxHeartbeats 20000000 in
theorem windowM : mTest = true := by decide +kernel

end

end QS.ClockCurve.Rational.Projection
