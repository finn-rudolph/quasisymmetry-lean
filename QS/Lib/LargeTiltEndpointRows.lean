module

public import QS.Lib.LargeTiltEndpointTrial
public import QS.Lib.ParticularPlaceFormula

/-!
The eight pressure comparisons at dY = −12. The two jets are computed
from the chart by the same recurrence. In the first jet retain the
profile h until combining degrees 8 and 10. Only after excluding A ≠ 0
do we use the second, longer jet.
-/

@[expose] public section

namespace QS.LargeTilt.Endpoint.Rows

open PressurePlace Formula ActiveClock Packed

noncomputable section

def A := x 0
def B := x 1
def T := x 2
def W := x 3
def Y := x 4

def next (p : Formula) (b : ℤ) := add (mul p Y) (c b)
def line (a b : ℤ) := next (c a) b
def quad (a b d : ℤ) := next (line a b) d
def cubic (a b d e : ℤ) := next (quad a b d) e

def fourth := mul (mul A A) (mul (line 1 (-16)) (line 2 3))

def fifth := mul (mul A B) (line 505 (-6396))

/-- The order-six equation is used also when A = 0. -/
def sixth :=
  let a := cubic 3477 (-109296) (-218064) 13195008
  let t := line (-49000) 308000
  add (add (mul (mul (mul A A) A) a) (mul (mul B B) (c (-504000))))
    (add (mul T t) (mul W (c (-15750))))

/-- The h-free combination 5 R₁₀ + A(Y+14)R₈. Once B vanishes the
remaining factor is linear in A³,T,W. -/
def tenth :=
  let a := next (next (cubic 4336464 1470426243 (-12021388572) (-173864000832))
    20884601088) 16717863849984
  let b := quad 2872109625 (-65468571000) (-1145439212400)
  let t := cubic 2189310200 (-83788866000) 1145356374400 1208834726400
  let w := quad (-202702500) (-2770267500) 1621620000
  mul (mul A A) (add (add (mul (mul (mul A A) A) a) (mul (mul B B) b))
    (add (mul T t) (mul W w)))

def ninth := mul (mul B T) (line 173 (-2332))

def twelfth :=
  let b := line 2280 (-19968)
  let t := quad (-20) 992 1696
  let w := line (-9) (-90)
  mul T (add (mul (mul B B) b) (add (mul T t) (mul W w)))

def fifteenth :=
  let b := line 3566208 (-8821248)
  let t := quad (-239525) 9392984 (-29460944)
  let w := line (-19440) (-181440)
  mul (mul B T) (add (mul (mul B B) b) (add (mul T t) (mul W w)))

def eighteenth :=
  let b := line 1333248 5747712
  let bt := quad (-381577) 12993880 (-57626128)
  let bw := line (-7776) (-69984)
  let t := cubic 2410 (-75876) 56208 1593088
  let w := quad 729 8343 36288
  mul T (add (mul (mul B B) (add (mul (mul B B) b) (add (mul T bt) (mul W bw))))
    (mul T (add (mul T t) (mul W w))))

/-- The normalized pressure polynomial `Frame.pressure` equals 16R. -/
def compare (p : Packed) (n : ℕ) (k l : ℤ) (f : Formula) : Bool :=
  check (times (const k) p)
    (times (const (l * Int.ofNat (scale^n))) ⟨f.poly,f.safe⟩)

def combine (p : Trial) : Packed :=
  plus (times (const 5) (row p 10))
    (times (times (const (Int.ofNat (scale^2))) (times (v 0) (plus (v 4) (const 14))))
      (row p 8))

def first := trial false 10
def last := trial true 18

def firstTest : Bool :=
  checked first false 10 &&
  compare (row first 4) 4 25 (-96) fourth &&
  compare (row first 5) 5 5 1 fifth &&
  compare (row first 6) 6 2625 2 sixth &&
  compare (combine first) 10 78828750 (-1) tenth

def lastTest : Bool :=
  checked last true 18 &&
  compare (row last 9) 9 9 (-7) ninth &&
  compare (row last 12) 12 27 (-2) twelfth &&
  compare (row last 15) 15 29160 (-1) fifteenth &&
  compare (row last 18) 18 21870 (-1) eighteenth

end
end QS.LargeTilt.Endpoint.Rows
