module

public import QS.Proofs.AlgStarSection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The integer vector field for the six signed coordinates.
Multiply by 32 to avoid denominators. The order throughout is
x,t,a,b,s,y, followed by the two constant profiles d,h. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries

open PressurePlace Formula NRow PowerSeries

noncomputable section

def sc (k : ℤ) (p : Formula) := mul (c k) p

def spin : Formula :=
  let X := Formula.x 0
  let T := Formula.x 1
  let A := Formula.x 2
  let B := Formula.x 3
  let S := Formula.x 4
  let Y := Formula.x 5
  let D := Formula.x 6
  let P := add (mul T (add (c 80) (sc (-1) (mul (mul D Y) (add Y (c 8))))))
    (mul B (add (sc 8 (mul Y D)) (c (-80))))
  let Q := add (mul T (add (mul A (add (sc 12 Y) (c 208))) (mul Y (add (sc 6 Y) (c 84)))))
    (add (mul B (add (sc (-192) A) (add (sc (-56) Y) (c (-144))))) (sc (-80) S))
  let U := mul (mul T B) (mul Y (add (sc 2 Y) (c 32)))
  let V := add (mul (mul A Y) (add (sc (-8) A) (add (sc (-2) Y) (c (-32)))))
    (add (mul B (add (mul B (add (sc (-8) Y) (c 64))) (sc 64 S))) (sc (-64) Y))
  let Z := add (mul B (add (sc (-320) A) (sc 16 Y)))
    (mul S (add (sc (-192) A) (add (sc (-8) Y) (c (-64)))))
  add (mul X (add (mul X P) Q)) (add (mul T (add U V)) Z)

def velocity (i : ℕ) : Formula :=
  let X := Formula.x 0
  let T := Formula.x 1
  let A := Formula.x 2
  let B := Formula.x 3
  let S := Formula.x 4
  let Y := Formula.x 5
  let D := Formula.x 6
  let L := add A (sc (-1) (mul B T))
  match i with
  | 0 => sc 32 (mul (add X (sc (-1) L)) X)
  | 1 => sc 32 (mul B (add (mul T T) (c (-1))))
  | 2 => sc 4 (add (mul A (add (sc (-8) L) (add (sc (-16) A) (c 16))))
      (add (sc 4 (mul X (add A (c 1))))
        (mul Y (add (sc (-2) L) (mul X (add (c 6) (sc (-1) (mul D X))))))))
  | 3 => sc 32 (add S (sc (-1) (mul L B)))
  | 4 => spin
  | 5 => sc 64 (mul (add (c 1) (add (sc (-1) X) (sc (-1) A))) Y)
  | _ => c 0

def mRate : Formula :=
  add (c 4) (add (sc (-1) (Formula.x 0)) (add (sc (-6) (Formula.x 2))
    (sc 4 (mul (Formula.x 3) (Formula.x 1)))))

def nRate : Formula :=
  add (sc 5 (mul (Formula.x 3) (Formula.x 1))) (sc (-7) (Formula.x 2))

variable {K : Type} [Field K]

namespace Input

variable (p : Input K)

def state := args p.x p.t p.a p.b p.s p.y (PowerSeries.C p.d) (PowerSeries.C p.h)

theorem mRate_val : mRate.val p.state = 4-p.x-2*p.a-4*p.L := by
  simp only [mRate,sc,Formula.val,state,args,L]
  push_cast
  ring

theorem nRate_val : nRate.val p.state = 5*p.b*p.t-7*p.a := by
  simp only [nRate,sc,Formula.val,state,args]
  push_cast
  ring

theorem Flow.velocity_val [Algebra ℂ K] {p : Input K} (f : p.Flow) (i : ℕ) (hi : i < 6) :
    (velocity i).val p.state = 32*euler (p.state i) := by
  have ha := f.a
  have hs := f.s
  interval_cases i <;> simp only [velocity,sc,spin,Formula.val,state,args] <;> push_cast
  · rw [f.x,L]; ring
  · rw [f.t]; ring
  · unfold qForm at ha
    linear_combination -4*ha
  · rw [f.b,L]; ring
  · apply mul_left_cancel₀ (Path.pos (K := K) 3 (by decide))
    push_cast
    simp only [qForm,sForm] at ha hs
    linear_combination -4*hs+(-3*p.t*p.y+24*p.b+48*p.t)*ha
  rw [f.y]
  ring

end Input
end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries
