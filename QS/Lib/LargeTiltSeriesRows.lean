module

public import QS.Lib.AlgLargeTiltFrame

/-!
The boundary flow on the large-tilt chart in a form that can be evaluated on truncated
series. The last two coordinates are the constant profiles. The evaluation
lemmas identify the expressions with the common chart before any series
calculation.
-/

@[expose] public section

namespace QS.LargeTilt.Series

inductive Axis where
  | u | v | a | b | s | y | w | d | h

def point {R : Type} (p : Frame R) (d h w : R) : Axis → R
  | .u => p.u
  | .v => p.v
  | .a => p.a
  | .b => p.b
  | .s => p.s
  | .y => p.y
  | .w => w
  | .d => d
  | .h => h

def origin {R : Type} [Zero R] (d h : R) : Axis → R
  | .d => d
  | .h => h
  | _ => 0

def mass : Axis → ℕ
  | .a => 8
  | .s => 32
  | _ => 1

/-- Only ring operations enter the coefficient calculation. -/
inductive Form where
  | x (i : Axis)
  | c (k : ℕ)
  | neg (p : Form)
  | add (p q : Form)
  | sub (p q : Form)
  | mul (p q : Form)
  | pow (p : Form) (k : ℕ)

namespace Form

def val {R : Type} [CommRing R] (z : Axis → R) : Form → R
  | .x i => z i
  | .c k => k
  | .neg p => -p.val z
  | .add p q => p.val z + q.val z
  | .sub p q => p.val z - q.val z
  | .mul p q => p.val z * q.val z
  | .pow p k => p.val z ^ k

def radial : Form :=
  let u := x .u
  let a := x .a
  let t := sub u a
  add (add (mul (c 4) t) (mul (mul (c 16) a) t))
    (mul (x .y) (sub (add (sub (mul (c 6) u) (mul (mul (c 2) u) a))
      (mul (mul (c 2) (x .v)) (x .b))) (x .d)))

def spin : Form :=
  let u := x .u
  let v := x .v
  let a := x .a
  let b := x .b
  let s := x .s
  let y := x .y
  let d := x .d
  let m := mul
  let l := sub (sub (sub (sub (sub (add (sub (sub (sub
    (m (m (m (neg (c 20)) u) a) b) (m (m (c 9) u) b)) (m (m (c 4) u) s))
    (m (m (c 13) v) a)) (m (m (c 4) v) (pow b 2))) (m (c 5) v))
    (m (m (c 12) a) b)) (m (m (c 8) a) s)) (m (c 5) b)) (m (c 9) s)
  let t := add (add (sub (sub (add (sub (sub (sub (sub (add (add
    (m (m (c 16) (pow u 2)) v) (m (m (c 4) (pow u 2)) b)) (m (m (m (c 8) u) v) a))
    (m (m (c 21) u) v)) (m (m (c 14) u) b)) (m (m (c 2) u) s))
    (m (m (c 8) (pow v 2)) b)) (m (m (c 2) v) (pow a 2)))
    (m (m (c 3) v) a)) (m (m (c 2) v) (pow b 2))) (m (m (c 2) v) d)) (m (m (c 2) b) d)
  let q := add (sub (sub (m (m (m (c 2) u) v) a) (m (m (c 6) u) v))
    (m (m (c 2) (pow v 2)) b)) (m v d)
  add (add (m (c 16) l) (m (m (c 4) y) t)) (m (pow y 2) q)

def rhs : Axis → Form
  | .u => sub (mul (sub (x .a) (c 1)) (x .u)) (mul (x .b) (x .v))
  | .v => add (mul (sub (x .a) (c 1)) (x .v)) (mul (x .b) (x .u))
  | .a => radial
  | .b => sub (x .s) (x .b)
  | .s => spin
  | .y => mul (mul (c 2) (sub (sub (x .u) (c 1)) (x .a))) (x .y)
  | .w => mul (sub (sub (mul (c 4) (x .u)) (c 5)) (mul (c 2) (x .a))) (x .w)
  | _ => c 0

/-- Group products in the pressure polynomial by their power of y.
Keeping the linear part separate also displays the missing a₁ mode. -/
def residual : Form :=
  let u := x .u
  let v := x .v
  let a := x .a
  let b := x .b
  let s := x .s
  let y := x .y
  let d := x .d
  let h := x .h
  let m := mul
  let r := add (add (add (m (neg (c 32)) (pow u 4)) (m (m (c 88) (pow u 3)) a))
    (m (c 20) (pow u 3))) (m (m (c 32) (pow u 2)) (pow v 2))
  let r := add (sub (add (sub r (m (m (m (c 72) (pow u 2)) v) b))
    (m (m (c 36) (pow u 2)) a)) (m (m (c 8) (pow u 2)) (pow b 2))) (m (c 16) (pow u 2))
  let r := sub (sub (sub (sub r (m (m (m (c 56) u) (pow v 2)) a))
    (m (m (c 20) u) (pow v 2))) (m (m (m (m (c 104) u) v) a) b)) (m (m (m (c 78) u) v) b)
  let r := add (sub (sub (sub r (m (m (m (c 64) u) v) s))
    (m (m (c 4) u) (pow a 3))) (m (m (c 40) u) (pow a 2))) (m (m (m (c 4) u) a) (pow b 2))
  let r := add (sub (sub (sub r (m (m (c 49) u) a))
    (m (m (c 10) u) (pow b 2))) (m (m (m (c 4) u) b) s)) (m (m (c 8) (pow v 3)) b)
  let r := sub (add (sub (add r (m (m (c 64) (pow v 2)) (pow a 2)))
    (m (m (c 26) (pow v 2)) a)) (m (m (c 16) (pow v 2)) (pow b 2))) (m (c 21) (pow v 2))
  let r := add (add (add (add r (m (m (m (c 44) v) (pow a 2)) b))
    (m (m (m (c 6) v) a) b)) (m (m (m (c 28) v) a) s)) (m (m (c 4) v) (pow b 3))
  let r := sub (add (sub (sub r (m (m (c 13) v) b)) (m (m (c 12) v) s))
    (m (c 16) (pow a 4))) (m (c 16) (pow a 3))
  let r := add (sub (sub (sub (add r (m (c 10) (pow a 2))) (m (m (c 16) a) (pow b 2)))
    (m (c 7) (pow b 2))) (m (m (c 4) b) s)) (m (c 4) (pow s 2))
  let t := add (add (add (m (c 16) (pow u 4)) (m (m (c 96) (pow u 3)) a))
    (m (c 18) (pow u 3))) (m (m (c 144) (pow u 2)) (pow v 2))
  let t := add (sub (sub (sub t (m (m (m (c 16) (pow u 2)) v) b))
    (m (m (m (c 24) (pow u 2)) a) d)) (m (m (c 20) (pow u 2)) a)) (m (m (c 20) (pow u 2)) (pow b 2))
  let t := sub (add (sub (sub t (m (m (c 6) (pow u 2)) d))
    (m (c 29) (pow u 2))) (m (m (m (c 64) u) (pow v 2)) a)) (m (m (c 46) u) (pow v 2))
  let t := sub (add (sub (add t (m (m (m (m (c 16) u) v) a) b))
    (m (m (m (c 6) u) v) b)) (m (m (c 24) u) (pow a 3))) (m (m (c 44) u) (pow a 2))
  let t := sub (sub (add (add t (m (m (m (c 10) u) a) d))
    (m (m (c 24) u) a)) (m (m (c 6) u) (pow b 2))) (m (m (m (c 4) u) b) s)
  let t := add (sub (sub (add t (m (m (c 8) u) d)) (m (c 27) u))
    (m (m (c 16) (pow v 3)) b)) (m (m (c 12) (pow v 2)) (pow a 2))
  let t := sub (add (add (sub t (m (m (m (c 24) (pow v 2)) a) d))
    (m (m (c 14) (pow v 2)) a)) (m (m (c 2) (pow v 2)) d)) (m (c 4) (pow v 2))
  let t := sub (add (add (sub t (m (m (m (c 8) v) (pow a 2)) b))
    (m (m (m (c 6) v) a) b)) (m (m (m (c 4) v) a) s)) (m (m (m (c 10) v) b) d)
  let t := add (sub (add (add (sub t (m (m (c 5) v) b)) (m (m (c 10) v) s))
    (m (m (c 10) (pow a 2)) d)) (m (m (c 6) a) d)) (m (m (c 2) (pow b 2)) d)
  let q := m (add (pow u 2) (pow v 2)) (add (sub (sub (sub (sub (add
    (m (c 48) (pow u 2)) (m (m (c 12) u) a)) (m (m (c 24) u) d)) (m (c 20) u))
    (m (m (c 12) v) b)) (pow d 2)) (m (c 16) h))
  let q := sub (add (sub (add q (m (m (c 8) (pow u 2)) (pow a 2)))
    (m (m (c 26) (pow u 2)) a)) (m (c 6) (pow u 2))) (m (m (m (m (c 8) u) v) a) b)
  let q := add (sub (sub (add (add q (m (m (m (c 2) u) v) b))
    (m (m (m (c 6) u) a) d)) (m (m (c 7) u) d)) (m (m (m (c 2) v) b) d)) (pow d 2)
  sub (add (add (sub (m (c 16) r) (m (c 360) (add u a)))
    (m y (add (m (c 4) t) (m (c 30) d)))) (m (pow y 2) q)) (m (c 12) (x .w))

variable {R : Type} [CommRing R] (p : Frame R) (d h w : R)

theorem val_radial : radial.val (point p d h w) = p.radial d := by
  simp only [radial, val, point, Frame.radial, Nat.cast_ofNat]

theorem val_spin : spin.val (point p d h w) = p.spin d := by
  simp only [spin, val, point, Frame.spin, Nat.cast_ofNat]

-- Simplify the 101 monomials of the common pressure formula in one pass.
set_option maxHeartbeats 800000 in
theorem val_residual : residual.val (point p d h w) = p.pressure d h w := by
  simp only [residual, val, point, Frame.pressure, Nat.cast_ofNat]

end Form

end QS.LargeTilt.Series
