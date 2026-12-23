module

public import QS.Proofs.PlaceTiltLiftBothTest

/-! Coordinates for K. W = n I₂, χ = W²/n⁴, D = b₀₂ − b₂₀.
Use one common denominator for the rational constants in the five
Taylor columns. Every use is checked after substitution. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

open Formula Cert Face Rows Taylor

noncomputable section

def den : ℤ :=
  32268964280114548598154366055846177415214754332831756130938334794604579433475618098924454523410048000

def frac (p q : ℤ) := sc (p * (den/q)) (x 0)
def timesQ (p q : ℤ) (f : Formula) := mul (frac p q) f

def here (e : ℕ → ℂ) (A S : ℂ) (i : ℕ) :=
  if i = 0 then (1:ℂ)/den else
  if i = 4 then Δ e else
  if i = 18 then S else
  if i = 19 then A else e i

def mods : List Rule := [⟨0,1,1,den,18⟩,⟨18,2,-119795,3711,8⟩,⟨19,2,-3711,57904,8⟩]

def ni := x 3
def χ := mul (sqF W) (power ni 4)
def D₀ := x 4
def I₀ := x 36
def K₁ := add (timesQ 78975346 10405656 W) (frac (-219819483) 10405656)
def G₁ := add (frac 128072765921841 154461557664) (timesQ 8979092611776 154461557664 W)

/-- R = j₂/n, recovered from G and K at order one. -/
def R (D : Formula) :=
  timesQ 1 3 (subF (subF (subF G₁ (sc 3 K₁)) (sc 8 (sqF D))) (sc 4 (x 30)))

def params (D H : Formula) (i : ℕ) :=
  if i = 25 then add K₁ D else
  if i = 26 then c 0 else
  if i = 27 then add K₁ (sc 2 D) else
  if i = 28 then
    add (add (x 30) (timesQ 1 3 (R D)))
      (add (sc 2 (sqF D)) (add (timesQ (-1834833) 86856 D) (frac 10436082 86856))) else
  if i = 31 then x 29 else
  if i = 32 then mul n (R D) else
  if i = 34 then mul ni (R D) else
  if i = 36 then H else
  if i = 37 then subF (sc (-2) K₁) (frac 169 4) else x i

def aInv := timesQ (-57904) 3711 alpha

def one : Triple Formula :=
  let u := mul s (x 35)
  ⟨timesQ (-1237) 433569 u,timesQ (-2474) 433569 u,timesQ (-57352) 1300707 (x 35)⟩

/-- At the second step the tilt and speed have a common factor n²/A.
The spin has one further factor S. -/
def two (D : Formula) : Triple Formula :=
  let u := mul aInv (sqF n)
  let t := add (timesQ (-1008534) 41400715 D)
    (add (timesQ (-18436132969411512328) 2414160170697507925473 χ) (frac (-44112113) 331205720))
  let v := add (timesQ (-3025602) 41400715 D)
    (add (timesQ (-55942760341679784349) 2414160170697507925473 χ) (frac 198869381 331205720))
  let y := add (timesQ (-196446) 2178985 D)
    (add (timesQ 1613579385880686613 127061061615658311867 χ) (frac 8380503 17431880))
  ⟨mul u t,mul u v,mul (mul u s) y⟩

def col (a b c : Formula) (tail : Seq) : Seq
  | 0 => a
  | 1 => b
  | 2 => c
  | i+3 => tail i

def plan (D H : Formula) (t : ℕ → Triple Formula) : Plan :=
  ⟨col alpha one.X (two D).X (fun i => (t i).X),
   col alpha one.V (two D).V (fun i => (t i).V),
   col spin one.U (two D).U (fun i => (t i).U),
   params D H⟩

def atTwo := plan D₀ I₀ (fun _ => ⟨c 0,c 0,c 0⟩)

def verify (T : Plan) (j : ℕ) :=
  Rule.check mods (T.ric j) && Rule.check mods (T.row 4 rowQ j) &&
    Rule.check mods (T.row 5 rowC j)

theorem second_motion : verify atTwo 2 = true := by decide +kernel

end
end QS.PressurePlace.LiftJet.Line.Both
