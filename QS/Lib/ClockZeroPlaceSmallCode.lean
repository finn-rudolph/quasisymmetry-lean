module

public import QS.Lib.ClockZeroPlaceCombination
public import QS.Data.ClockDiskInputRow42

/-!
# Signed comparisons at zero spin residue

Use p = R + S and Y = j(S - R) for the first two comparisons. At
a pole of p with p - jY small the chart uses the full p and p - jY.
Only the opposing tilt -jn/K needs the higher comparisons. Here P is
the pole exponent of p in units of ord k.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code.Small

open PressurePlace PressurePlace.Face ClockPhase Formula Cert RowLift

noncomputable section

def halves (i : ℕ) :=
  if i < 5 then Formula.x i else if i < 12 then add (Formula.x i) (Formula.x (i+7)) else
  if i < 19 then mul (num 2) (Formula.x i) else Formula.x i

def halved (p : CPoly) := PressurePlace.Face.reduce (substitute halves 45 p).poly
def halfOk (p : CPoly) := guards p && (substitute halves 45 p).safe

def jn := mul J n
def two := mul (num 2) jn
def raw : Model := ⟨jn,num 1,num 1,two,mul P jn,mul B jn⟩
def joint := weights kt dt rt kt
def pentagon : List Vec := [(1,2,2),(1,2,-2),(1,-2,2),(1,0,-2),(1,-2,0)]

def factorQ (a b : Formula) :=
  sum [sq (add a b),mul (num 2) a,b,num (-2)]
def factorC (a b : Formula) :=
  let s := add a b
  sum [mul (num 6) (sq a),mul a (poly s [-137,-57,-6]),poly s [250,193,40,3]]

def q0 := prod [num (-16),sq n,factorQ P B]
def c0 := prod [num (-16),cube n,factorC P B]

def oppQ := moved (-1) q
def oppC := moved (-1) signedC
def opp (p : CPoly) := moved (-1) (cut p)
def cap := weights dt dt (-2,0,0) kt
def edge : List Vec := [(1,0,0),(1,2,0),(0,0,1)]
def small : Model := ⟨X,jn,mul jn Q,neg two,neg (mul P jn),two⟩
def q2 := prod [num 8,sq n,add H (prod [sq n,Q,poly P [-2,-3,1]])]
def c2 := prod [num 8,cube n,add (mul H (poly P [13,9]))
  (prod [sq n,Q,poly P [118,135,34,3]])]

def extend := weights dt dt rt kt
def box : List Vec := [(1,0,0),(1,2,0),(1,0,-4),(1,2,-4)]
def reverse : Model := ⟨X,num 1,num 1,neg two,neg (mul P jn),neg (mul B jn)⟩
def q3 := prod [num (-8),sq n,factorQ B P]
def c3 := prod [num (-8),cube n,factorC B P]

def last := weights dt dt (-4,0,0) kt
def finalData : Model :=
  ⟨mul (num 4) jn,mul P jn,mul jn Q,neg two,neg (mul P jn),mul (num 4) jn⟩

def rows : List Term :=
  [⟨opp q,dt,mul (cube n)
      (poly P [155520,547008,-85920,-401392,-180400,-35594,-2195,154,11])⟩,
   ⟨opp signedC,(2,1,0),mul (sq n)
      (poly P [139968,-58176,-83856,-6012,3524,819,-3,-8])⟩,
   ⟨opp signedM,(6,1,0),mul n (poly P [15552,-3072,-11952,-1744,256,28,-4])⟩,
   ⟨opp signedN,(6,1,0),mul J (poly P [0,-96,96,10,-11,1])⟩]

def determinant :=
  prod [num (-1728),power n 5,P,poly P [-4,1],poly P [-1,1],poly P [2,1],
    poly P [3,1],poly P [6,1],poly P [-18,6,1]]

def special : Model :=
  ⟨mul (num 4) jn,jn,mul jn Q,neg two,neg jn,mul (num 4) jn⟩

def lastThree : List Term :=
  [⟨opp q,dt,mul (num 9780918) (cube n)⟩,
   ⟨opp signedC,(2,1,0),mul (num 612850) (sq n)⟩,
   ⟨opp signedN,(6,1,0),mul (num (-574)) J⟩]

def obstruction :=
  sum [prod [num 1491,J,Formula.x 39,power n 4],prod [num (-4074),D,power n 5],
    prod [num 1635984,power n 7,Q],mul (num 10836) (power n 5)]

def result := prod [num 4,add (mul (num 7185024) (power n 5)) (mul (num (-13)) obstruction)]

structure Checks : Prop where
  hq : halfOk q = true
  hc : halfOk signedC = true
  qa : test joint pentagon (4,1,1) (halved q) raw q0 = true
  ca : test joint pentagon (6,1,1) (halved signedC) raw c0 = true
  oq : moveOk (-1) q = true
  oc : moveOk (-1) signedC = true
  qb : test cap edge (2,1,0) oppQ small q2 = true
  cb : test cap edge (4,1,0) oppC small c2 = true
  mq : moveOk (-1) (cut q) = true
  mc : moveOk (-1) (cut signedC) = true
  mm : moveOk (-1) (cut signedM) = true
  mn : moveOk (-1) (cut signedN) = true
  qc : test extend box (4,1,1) (opp q) reverse q3 = true
  cc : test extend box (6,1,1) (opp signedC) reverse c3 = true
  lastRows : checks last edge finalData rows determinant = true
  three : checks last edge special lastThree result = true

namespace Disk

/-- Slots 20 and 21 hold the scaled seventh jets. Slots 22 through
24 hold the three additional profile and mode values of the disk. -/
def project (i : ℕ) :=
  if i = 4 then translate (-1) 4 else
  if i < 31 then signed i else if i < 35 then zeroF else
  if i < 39 then signed i else if i < 42 then Formula.x (i-17) else
  if i = 42 then mul (power (Formula.x 1) 15) (Formula.x 20) else
  if i = 43 then mul J (add (mul (power (Formula.x 1) 10) (Formula.x 21))
    (neg (mul (power (Formula.x 1) 15) (Formula.x 20)))) else if i < 48 then Formula.x (i-13) else Formula.x (i+6)

def row := cut Quartic.row42
def valid := row.all (fun e => decide (e.2 < 256^48)) && (substitute project 48 row).safe
def shifted := PressurePlace.Face.reduce (substitute project 48 row).poly
def atK : Model :=
  ⟨prod [num 4,X,jn],mul X jn,mul jn Q,neg two,neg jn,mul (num 4) jn⟩

def answer :=
  prod [num 2,ni,add (prod [num (-4),Formula.x 20,Q]) (mul X (sum [
    mul (num (-4)) (Formula.x 21),prod [num 1491,J,Formula.x 39,power n 5],
    prod [num (-4074),D,power n 6],prod [num 1095444,power n 8,Q],
    mul (num 10836) (power n 6)]))]

def weight := weights (1,0,0) (1,0,0) (-4,0,0) kt
def check := valid && test weight axis (9,0,0) shifted atK answer

end Disk

end

end QS.ClockCurve.Curve.ZeroPlace.Code.Small
