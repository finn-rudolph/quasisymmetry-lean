module

public import QS.Lib.IndependentClockExclusionSeriesClear

/-! The cubic profile pivot from the third coefficient of z⁵ M.
Keep the inverse clock rate and the independent mixed cubic entry. -/

@[expose] public section

namespace QS.ClockExclusion.Series.Cubic

open ActiveClock PressurePlace PressurePlace.Face Formula Edge

noncomputable section

def E₀ := Formula.add (x 27) (Formula.mul (.c (-1)) (x 25))

def b := Formula.add (x 30) (Formula.mul (.c (-1)) (x 28))

def pp := sum [.c (-5),Formula.mul (.c 8) (x 25),Formula.mul (.c (-10)) (x 27)]

def replacements := [(26,empty),(37,pack pp),(50,empty)] ++ Initial.corrections

def G := sum [.c (-891),Formula.mul (.c (-2160)) (power E₀ 2),
  Formula.mul (.c (-2880)) E₀,Formula.mul (.c 144) b]

def J := sum [.c (-1218),Formula.mul (.c (-3456)) (power E₀ 2),
  Formula.mul (.c (-3888)) E₀,Formula.mul (.c (-432)) b]

def formM := sum [Formula.mul G (power (x 2) 2),Formula.mul J (power (x 39) 2),
  prod [.c 144,x 29,x 39,Formula.add (Formula.mul (x 3) (power (x 39) 2)) (Formula.mul (.c (-3)) (x 2))]]

theorem check : Series.compare (M 3) replacements formM = true := by decide +kernel

end
end QS.ClockExclusion.Series.Cubic
