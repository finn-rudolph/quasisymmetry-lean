module

public import QS.Proofs.PlaceTiltLiftBothHigh

/-! M₃ contains W b₁₂. Eliminate this term in N₃, whose coefficient
of S now has only Wχ, W and the constant term. Since S is imaginary,
that coefficient must vanish separately. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

open Formula Cert Face Rows Taylor

noncomputable section

/-- M₃ divided by 12 A n S. -/
def residual :=
  let p := quadχ
    (frac (-2594698737764817504643816288819720877085259426344505016375)
      440468491951289173335618475954428505628449951420786148185674)
    (frac (-10890286590177304975102289130215713192534837118340175)
      2904411516401138762896074252001248472327215927472758)
    (frac 217788294706366695978581537244258959199785 307387086015399641752136290538890965264)
  let q := add (timesQ (-986435028040) 187982077761 W) (timesQ 2316160 3902121 (x 30))
  add (mul W (add p q)) (frac 191688836634763 10678242080)

def real₃ :=
  let t := linχ (frac 108107568449821736471657240 31344983312514120542275713)
    (frac (-1785867831816045054) 7639369789614223)
  mul ni (add (mul (x 29) t) (timesQ (-57904) 3711 (x 46)))

def pivot := linχ (c 161191517567997785543680644917690632257100)
  (c 18029865042946081882318585762536385284965160)
def offset : ℤ := 355459207209311870112594377565369609166259613
def relation := add (mul W pivot) (c offset)
def scale₃ : ℤ := 54253181437960775536831053316213418820525

def m₃ := sc 12 (mul alpha (mul n (mul s residual)))
def n₃ :=
  let g := subF (sc (scale₃ * 463232) residual) (sc (2*55665) relation)
  sc 360 (mul (power alpha 4) (add (mul s (mul n g)) (sc (scale₃ * 55665) real₃)))

theorem third_m : Rule.check mods (subF (series.row 4 leanM 3) m₃) = true := by
  decide +kernel

theorem third_n : Rule.check mods
    (subF (sc (scale₃ * 55665) (series.row 7 fullN 3)) n₃) = true := by
  decide +kernel

end
end QS.PressurePlace.LiftJet.Line.Both
