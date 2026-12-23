module

public import QS.Lib.IndependentClockExclusionSeriesFourth
public import QS.Lib.RowLiftAltLaurent

/-! One combination for the moving terms of the ordinary fast branch.
Throughout this comparison κ² = −4, n² = −2A², V₁ = U₂ = 0.
The symbols X,V,U refer to the normalized tilt, speed and spin.

Begin with 160(N₅−48(M₆+A M₅)) using the integer rows. Eliminate V₅,
V₄ with Q₅,Q₄ and X₅,X₄ with Riccati. Subtract (160V₂−237n²)N₃.
Use Q₃ for V₃. Only the displayed terms in V₂ and the two oscillator
pairs survive modulo the scalars. This avoids solving for any of the
free speed or spin data. -/

@[expose] public section

namespace QS.ClockExclusion.Series.Pulse

open ActiveClock Cert PressurePlace PressurePlace.Face Formula Edge Cubic RowLiftAlt

noncomputable section

def B := sum [x 28,prod [.c (-1),x 30]]
def V₂ := x 49
def V₃ := x 58
def X₄ := x 66
def X₅ := x 75

def r4 := sum [prod [.c (-12),X₄],power n 4,prod [.c 2,n,t],prod [.c 2,power n 2,V₂]]

def r5 := sum [prod [.c (-8),X₅],prod [.c (-4),A,X₄],prod [A,power n 4],
  prod [power n 2,V₃],prod [.c (-2),A,power n 2,V₂]]

def q5 := sum [prod [.c (-1024),n,W],prod [.c (-288),E₀],.c (-136)]

def q4 := prod [A,sum [prod [.c (-960),n,W],prod [.c 1536,E₀],.c 960]]

def t5 := sum [prod [.c (-1024),n,W],prod [.c (-16896),E₀],.c 5632]

def t4 := prod [A,sum [prod [.c 6144,n,E₀,W],prod [.c 3072,n,W],prod [.c 13824,B],
  prod [.c (-9216),power E₀ 2],prod [.c (-38784),E₀],.c 14112]]

def n3 := sum [prod [.c 160,V₂],prod [.c (-237),power n 2]]

def q3 := sum [prod [.c (-135552),power n 3,W],prod [.c 309408,power n 2,E₀],
  prod [.c 268350,power n 2],prod [F,sum [prod [.c 30720,E₀],.c 19200],
    sum [W,prod [.c 4,t]]],prod [.c (-2560),power W 2],prod [.c (-84480),W,t],
    prod [.c (-140800),power t 2],prod [.c (-70080),V₂]]

def defect := sum [prod [.c 60,B],prod [.c 72,power E₀ 2],prod [.c 156,E₀],.c 47]

def leftover := prod [.c 46080,A,power n 2,V₂,defect]

def source := sum [
  prod [.c 288,power n 2,sum [prod [n,W],prod [n,t],prod [.c 10,E₀],.c 1],x 19],
  prod [.c 96,A,n,sum [prod [.c 6,n,W],prod [.c 6,n,t],prod [.c 24,E₀],.c 95],x 20],
  prod [.c (-1152),power n 2,x 21],prod [.c (-1152),A,n,x 22]]

def multiples : List (Formula × Packed) := [
  (.c 160,N 5),(.c (-7680),M 6),(prod [.c (-7680),A],M 5),
  (prod [.c (-160),q5],Q 5),(prod [.c (-160),q4],Q 4),
  (prod [.c (-80),t5],pack r5),(prod [.c (-40),t4],pack r4),
  (prod [.c (-1),n3],N 3),(prod [.c (-1),q3],Q 3)]

def combined (l : List (Formula × Packed)) :=
  Packed.collect (l.map fun e => Packed.times (pack e.1) e.2)

def residual := Packed.plus (combined multiples) (Packed.neg (pack (Formula.add leftover source)))

def transported : List (ℕ × Packed) := [
  (42,pack (prod [n,x 20])),(43,pack (prod [.c (-1),n,x 19])),
  (44,pack (prod [.c 2,n,x 22])),(45,pack (prod [.c (-2),n,x 21])),
  (51,pack (prod [power A 2,x 19])),(52,pack (prod [power A 2,x 20])),
  (53,pack (prod [.c (-2),power n 2,x 21])),(54,pack (prod [.c (-2),power n 2,x 22]))]

def shifts (p : Packed) : Packed :=
  ⟨lauSort 0 1 2 3 8 8 p.terms,p.ok && lauBound 0 2 8 8 (orAll p.terms)⟩

def tiltTerm (e : ℤ × ℕ) :=
  let j := digit e.2 2 / 2
  Packed.times (Packed.raw [(e.1,e.2 - 2*j*256^2)]) (pack (power (prod [.c (-2),power A 2]) j))

def normal (p : Packed) : Packed :=
  let u := contract (shifts (p.substs (transported ++ lastInputs)))
  let v := Packed.collect (u.terms.map tiltTerm)
  ⟨v.terms,u.ok && v.ok⟩

def fixed (i : ℕ) := i < 4 ∨ 25 ≤ i ∧ i < 40 ∨ i = 41

def onlyScalars (p : Packed) :=
  p.ok && p.terms.all fun e =>
    decide (e.1 = 0) || (decide (e.2 < 256^42) && (List.range 42).all fun i =>
      decide (digit e.2 i = 0 ∨ i < 4 ∨ 25 ≤ i ∧ i < 40 ∨ i = 41))

end
end QS.ClockExclusion.Series.Pulse
