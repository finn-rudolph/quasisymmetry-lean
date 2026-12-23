module

public import QS.Lib.IndependentClockExclusionSeriesCubic

/-! The third curl coefficient and a shorter fourth comparison.
Subtracting three times the indicated multiple of Q₃ from C₄
cancels V₂, V₃ and the first oscillator, so N₃ is unnecessary. -/

@[expose] public section

namespace QS.ClockExclusion.Series.Cubic

open ActiveClock PressurePlace PressurePlace.Face Formula Edge

noncomputable section

def A := x 39
def n := x 2
def F := x 3
def W := x 35
def t := x 41
def s := Formula.add (power n 2) (power A 2)

def curlInputs := [(29,empty)] ++ replacements
def lastInputs := [(57,pack (Formula.mul A s))] ++ curlInputs

def low := sum [prod [.c (-128),power E₀ 2],prod [.c (-64),E₀],prod [.c 6,x 25],
  prod [.c (-4),x 30],prod [.c 12,x 28],.c 2]

def med := sum [prod [F,sum [prod [.c (-16),E₀],.c (-10)]],
  prod [W,sum [prod [.c 24,E₀],.c 24]],prod [t,sum [prod [.c 36,E₀],.c 29]]]

def high := sum [prod [F,sum [prod [.c (-224),power E₀ 2],prod [.c (-238),E₀],
  prod [.c 6,x 25],prod [.c 8,x 30],.c (-65)]],
  prod [W,sum [prod [.c 48,E₀],.c 48]],prod [t,sum [prod [.c 72,E₀],.c 60]]]

def formC := prod [.c (-12),sum [prod [n,low],prod [power n 2,med],prod [power A 2,high]]]

def pivotQ := prod [.c 3,sum [prod [sum [prod [.c (-8),E₀],.c (-5)],F],
  prod [.c 2,W],prod [.c 4,t]]]

def combo := Packed.plus (CRow 4) (Packed.neg (Packed.times (pack pivotQ) (Q 3)))

def highQ := sum [prod [F,sum [prod [.c (-256),power E₀ 2],prod [.c (-180),E₀],
  prod [.c 12,x 25],prod [.c 16,x 30],.c (-20)]],
  prod [W,sum [prod [.c 48,E₀],.c 16]],prod [t,sum [prod [.c 48,E₀],.c 24]]]

def medQ := sum [prod [F,sum [prod [.c 8,E₀],.c 5]],prod [.c 14,W],prod [.c 8,t]]

def formCombo := prod [.c 12,A,sum [prod [s,highQ],prod [power n 2,medQ],
  prod [n,sum [prod [.c (-56),E₀],.c (-34)]]]]

theorem test_three : Series.compare (CRow 3) curlInputs formC = true := by decide +kernel
theorem test_four : Series.compare combo lastInputs formCombo = true := by decide +kernel

end
end QS.ClockExclusion.Series.Cubic
