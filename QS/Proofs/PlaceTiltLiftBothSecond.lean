module

public import QS.Proofs.PlaceTiltLiftBothSeries

/-! Second-order compatibility. The coefficient of M determines I₄.
After eliminating it, N gives an affine formula for D in χ. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

open Formula Cert Face Rows Taylor

noncomputable section

def current (D : Formula) :=
  let p := add (timesQ 94094 11133 (sqF D)) (timesQ (-30118224380723) 40970147564 D)
  let q := add (timesQ 49321751402 536324853 W)
    (add (timesQ (-115808) 11133 (x 30)) (frac 73624560357897223 11799402498432))
  let r := add (timesQ (-39487673) 3468552 D)
    (add (timesQ 18230119305185364946956197 405578908677181331479464 W) (frac 6910342775 41622624))
  add (mul (power n 3) (add p q)) (mul (mul ni W) r)

def gap₂ := add (timesQ (-2388018967364812285990000105) 21607141830093067093808724828 χ)
  (frac 740204959304799 98811573673264)

def balance := mul ni (subF I₀ (current D₀))

def m₂ := sc 96 (mul (sqF alpha) balance)
def n₂ :=
  let p := timesQ 926464 18555 balance
  let q := timesQ (-715198170247084832) 950251360062525 (mul (sqF n) (subF D₀ gap₂))
  sc 360 (mul (power alpha 5) (add p q))

theorem second_m : Rule.check mods (subF (atTwo.row 4 leanM 2) m₂) = true := by
  decide +kernel

theorem second_n : Rule.check mods (subF (atTwo.row 7 fullN 2) n₂) = true := by
  decide +kernel

end
end QS.PressurePlace.LiftJet.Line.Both
