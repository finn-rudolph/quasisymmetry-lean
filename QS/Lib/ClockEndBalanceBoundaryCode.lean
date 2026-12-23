module

public import QS.Lib.ClockEndBalancePlug
public import QS.Lib.ClockEndBalanceSteep

/-! The boundary case Y comparable to K. Put `x = −i n S` at leading
order and `Dk/k = i n R`. Then Y/K has residue nT with 2T = S²−1.
The cosine residues A and B are measured in units of `i n³` and `i n⁵`, respectively. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Cap.Boundary

open ActiveClock Form RowLift Slice.Lift

noncomputable section

def R := v 40
def S := v 41
def A := v 42
def B := v 43
def T := v 44
def Z := Form.plus (sq S) (num (-1))
def freq := times speed R
def y := times Slice.Lift.n T
def arc (m : ℕ) (a : Form) := times (raised Slice.Lift.n m) a

def nilSlot := Form.plus (num 1) (num (-1))

def src (i : ℕ) : Form :=
  if i ≤ 1 then num 1 else if i ≤ 3 then v i else
  if i = 4 then neg (times speed S) else
  if i = 5 then times speed (Form.plus R (neg S)) else
  if i < 12 then nilSlot else
  if i < 19 then times (raised (times (num 2) freq) (i-12)) y else
  if i = 19 then times Slice.Lift.J (arc 3 A) else
  if i = 20 then arc 3 A else
  if i = 21 then times Slice.Lift.J (arc 5 B) else
  if i = 22 then arc 5 B else if i < 25 then nilSlot else v i

def rt : Packed.Rule := ⟨2,[44],asPacked Z⟩
def rules := [rt,rt,rt,rt,rt,rt] ++ elementary ++ elementary

def q := Form.plus
  (prod [num 4,A,sum [R,neg S,num (-1)]])
  (times (sq Z) (sum [times (num 16) (sq R),prod [num 22,R,S],sq S,num (-4)]))

def col := sum [
  prod [num 2,A,Form.plus S (num (-1)),
    sum [prod [num 4,R,S],times (num 6) R,times (num (-22)) (sq S),times (num (-49)) S,num (-27)]],
  times (num 24) B,
  times (sq Z) (sum [times (num (-256)) (raised R 4),prod [num (-288),cube R,S],
    prod [num 248,sq R,sq S],times (num (-112)) (sq R),prod [num 324,R,cube S],
    prod [num (-336),R,S],times (num 11) (raised S 4),times (num (-67)) (sq S),num 56])]

def lin := sum [prod [num 192,sq R,sq S],prod [num 240,sq R,S],times (num 48) (sq R),
  prod [num (-246),R,cube S],prod [num (-278),R,sq S],prod [num (-30),R,S],times (num (-6)) R,
  times (num (-12)) (raised S 4),times (num (-109)) (cube S),times (num (-121)) (sq S),
  times (num 21) S,num 45]

def base := sum [prod [num 1024,raised R 5,S],prod [num 4992,raised R 4,sq S],
  times (num (-3072)) (raised R 4),prod [num 7360,cube R,cube S],prod [num (-7040),cube R,S],
  prod [num 3720,sq R,raised S 4],prod [num (-5736),sq R,sq S],times (num 1656) (sq R),
  prod [num 199,R,raised S 5],prod [num (-1502),R,cube S],prod [num 1339,R,S],
  times (num 3) (raised S 6),times (num (-18)) (raised S 4),times (num 126) (sq S),num (-111)]

def m := sum [times (num 12) (sq A),prod [A,Form.plus S (num (-1)),lin],
  prod [num 24,B,sum [times (num 2) R,times (num (-2)) S,num (-3)]],times (sq Z) base]

def goal (d : ℕ) (f : Form) := prod [num 64,raised Slice.Lift.n d,f]

theorem Q : check src large 4 jet_Q2_0 (-128) rules (goal 4 q) = true := by decide +kernel
theorem C : check src large 6 jet_C32_0 (-128) rules (goal 5 col) = true := by decide +kernel
theorem M : check src large 6 jet_Q3_0 (-128) rules (goal 6 m) = true := by decide +kernel

end

end QS.ClockCurve.Curve.Cap.Boundary
