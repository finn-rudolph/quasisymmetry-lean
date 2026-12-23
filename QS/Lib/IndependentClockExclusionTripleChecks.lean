module

public import QS.Lib.IndependentClockExclusionTripleModel

/-! Support bounds and carry checks for the quadratic expansions. -/

@[expose] public section

namespace QS.ClockExclusion.Triple

open ActiveClock RowLift Edge

noncomputable section

def Q₂ := take Triple.model 4 jet_Q2_0
def C₂ := take Triple.model 5 jet_C_0
def M₂ := take Triple.model 4 tailM
def N₂ := take Triple.model 7 jet_N_0

theorem codes_q : small_codes (splitBy (high 4) jet_Q2_0) = true := by decide +kernel
theorem codes_c : small_codes (splitBy (high 5) jet_C_0) = true := by decide +kernel
theorem codes_m : small_codes (splitBy (high 4) tailM) = true := by decide +kernel
theorem codes_n : small_codes (splitBy (high 7) jet_N_0) = true := by decide +kernel

theorem q_ok : Q₂.ok = true := by decide +kernel
theorem c_ok : C₂.ok = true := by decide +kernel
theorem m_ok : M₂.ok = true := by decide +kernel

end
end QS.ClockExclusion.Triple
