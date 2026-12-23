module

public import QS.Lib.AngularHOneDiff

/-! Common H1 vector field for `TransverseKernelRigidity` and `ParticularAlgebraicity`, to the
precision of the normal comparison. The variables z, h, k retain respectively the corrections
from j n ℓ c, j I c and (I²−j J) ℓ Y. The input w is the pressure pole itself, with no
division by its multiplier. -/

@[expose] public section

namespace QS.AngularHOne

inductive Coord where
  | x | t | a | b | s | y | dy | w | z | h | k

namespace System

open Form

def x := v Coord.x
def t := v Coord.t
def a := v Coord.a
def b := v Coord.b
def s := v Coord.s
def y := v Coord.y
def dy := v Coord.dy
def w := v Coord.w
def z := v Coord.z
def h := v Coord.h
def k := v Coord.k

def L := sub a (mul b t)
def M := sub b (mul a t)
def N := add s (sc 2 (mul a b))

def q := add (add (add (sc 8 (mul L a)) (sc 16 (sq a)))
    (add (sc (-16) a) (sc (-4) (mul x (add a (c 1))))))
  (add (mul y (sub (sc 2 L) (sc 6 x))) (mul dy (sq x)))

def qErr := sub (sc 4 (mul z (sub b (c 3)))) (sc 4 (mul x k))
def da := sc (1/8) (sub qErr q)
def e := add da (mul L a)
def H := add (add e (sq a)) (sq b)

def sy := add (sc 18 (mul dy (mul t (sq x)))) (mul y
  (add (add (sc 48 (mul t (add (c 1) L))) (mul (add (c (-12)) (sc 6 x)) M))
    (sub (sc 6 (sub N (mul H t))) (sc 132 (mul t x)))))

def spin := add (add (add (sc 48 (mul L s)) sy)
    (add (sc 24 (add (add (sc 3 (mul e b)) (sc 3 (mul a s)))
      (add (sc 3 (mul (sq a) b)) (cube b)))) (sc (-24) (sub (mul b H) (mul a N)))))
  (sub (add (sc 96 (mul t (add e (sc 2 (sq a))))) (sc 48 (add (mul L b) N)))
    (add (add (sc 192 (mul t a)) (mul x (sub (sc 120 (mul t a)) (sc 84 M))))
      (add (sc (-60) (add (mul b (sq x)) (mul N x)))
        (mul t (add (sc 48 x) (sc 60 (sq x)))))))

def spinErr := add
  (mul z (add (add (c (-504)) (sc 472 a))
    (add (sc (-764) (mul x a)) (add (sc (-648) (sq x)) (sc 676 x)))))
  (add (mul h (add (sc 192 (mul a x)) (sc 120 (sq x))))
    (sc 60 (mul k (sub (sq x) (sc 2 x)))))

def F : Coord → Form Coord
  | .x => sub (mul (sub x L) x) (sc 2 z)
  | .t => mul b (sub (sq t) (c 1))
  | .a => da
  | .b => sub s (mul L b)
  | .s => sc (1/24) (sub spinErr spin)
  | .y => sc 2 (mul (sub (sub (c 1) x) a) y)
  | .dy => sc 2 (mul (sub (sub (c 1) x) a) dy)
  | .w => mul (sub (sub (sub (c 4) (sc 2 a)) (sc 4 L)) x) w
  | .z => mul (sub (sc 2 (sub x (c 1))) L) z
  | .h => sc (-1) (mul L h)
  | .k => sc (-2) (mul a k)

def R := add (diff F H) (add (mul (add (sc 3 L) (mul b t)) H) (mul b N))
def O := add (diff F N) (add (mul (add (sc 3 L) (mul b t)) N) (mul b H))

def poly (u v r : ℚ) := add (add (sc u (sq x)) (sc v x)) (c r)
def six :=
  let K := add (sc (-336) (mul a (sub (sq a) (sq b))))
    (sub (mul (sq a) (poly (-144) (-464) 1200)) (mul (sq b) (poly (-144) 40 144)))
  let B := sub (mul a (add (add (mul H (poly 0 72 (-672))) (sc 48 R))
      (add (sc (-180) (cube x)) (poly (-308) 568 576))))
    (mul b (add (mul N (poly 0 72 48)) (sc 48 O)))
  let P := add (sc 48 (sub (sq H) (sq N))) (mul H (poly (-180) (-32) 240))
  let Q := add (sc (-180) (cube x)) (poly 196 120 (-384))
  let U := add (add (sc 2256 (sq a)) (mul a (poly 0 (-1056) (-3648))))
    (add (sc (-1680) (sq b)) (add (sc 1488 H) (poly (-252) (-984) 384)))
  let V := add (mul b (add (add (sc 336 (sub (sq a) (sq b))) (mul a (poly 0 504 (-480))))
    (add (sc 384 H) (poly (-36) (-1128) (-864)))))
    (mul N (add (sc 336 a) (poly 0 (-144) (-768))))
  add (add (add K B) (add P Q)) (sub (mul t V) (mul (sq t) (add U (sc 96 (mul b t)))))

def four :=
  let g := sub (c 1) (sq t)
  add (add (sub (sc 36 (mul y g)) (sc 84 (sq L)))
      (sub (sc 420 (mul L g)) (sc 36 (mul g H))))
    (add (sc 216 (mul M t)) (sub (c 48) (sc 432 (sq t))))

/-- The nonzero-tilt part, including the profile in both angular variables. -/
def shift :=
  let u := sub (sc 2 y) dy
  let m := mul t M
  add (add (mul (sub (sc 106 y) (sc 26 u)) (cube x))
      (mul (sq x) (add (add (sc (-60) y) (sc (-12) u))
        (sub (mul (sub (sc 6 u) (sc 42 y)) L)
          (mul (sub (sc 372 y) (sc 192 u)) (sq t))))))
    (mul x (add (add (sc (-108) y) (mul (add (sc 100 y) (sc 72 u)) L))
      (add (sc 1236 (mul y (sq t)))
        (add (sc (-30) (mul y (sub H (mul t N)))) (mul (sub (sc 72 u) (sc 84 y)) m)))))

def extra := add
  (mul z (add (mul a (poly (-1092) 1104 (-7168))) (poly (-2388) (-224) (-96))))
  (add (mul h (add (mul a (poly (-48) 912 3264)) (poly 528 1104 0)))
    (mul k (mul x (poly 180 (-232) 288))))

def pressure := add (add w (add six (mul y four))) (add shift extra)

def base (i : Fin 8) (v r s : ℚ) : Jet :=
  .add (.add (.c v) (.eps i)) (.add (.sc r .Y) (.sc s .T))

def origin : Coord → Jet
  | .x => .c 1
  | .a => base 0 (-1/5) (-353/1520) (26/285)
  | .b => base 1 (9/5) (3213/6080) (1497/1520)
  | .s => base 2 (-102/25) (-28649/15200) (-28993/11400)
  | .t => base 3 1 (225/1216) (25/304)
  | .w => .eps 4
  | .z => .eps 5
  | .h => .eps 6
  | .k => .eps 7
  | .y => .Y
  | .dy => .T

def row (n : ℕ) := init origin ((diff F)^[n] pressure)

end System
end QS.AngularHOne
