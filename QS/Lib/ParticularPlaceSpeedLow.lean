module

public import QS.Lib.ParticularPlaceSpeed
public import QS.Lib.ParticularPlaceNominal
public import QS.Lib.ParticularPlaceInterval
public import QS.Lib.ParticularPlaceRaw

/-! The three C faces for bounded tilt with speed up to linear growth.
The final chart uses k of amplitude 2, so that the speed has amplitude
J and there is no rational scaling of the polynomial test. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Rows

def belowW := weight 1 0 1
def belowV := weight 0 1 0

def belowModel (i : ℕ) :=
  match i with
  | 9 | 10 | 11 | 16 | 17 | 18 => nominal zeroF (c 1) (x 12) (x 4) (c 1) i
  | _ => unitK (model zeroF (c 1) (x 12) (x 4) (c 1)) i

def belowQ :=
  mul (mul (c 2) (x 4)) (add (mul (c 4) (power (x 12) 2)) (c 1))

def belowC :=
  let u := add (mul (c 16) (power (x 12) 2)) (c 7)
  mul (mul (c 6) (x 12)) (add (mul (x 4) u) (c 9))

theorem below_q_bound : ends belowW belowV 2 2 1 rowQ = true := by decide +kernel
theorem below_c_bound : ends belowW belowV 3 2 1 rowC = true := by decide +kernel

theorem below_q_check : check belowModel 39 (top belowW belowV 2 2 rowQ) belowQ = true := by
  decide +kernel

theorem below_c_check : check belowModel 39 (top belowW belowV 3 2 rowC) belowC = true := by
  decide +kernel

def jumpW := weight 1 1 1

def jumpModel := unitK (nominal zeroF (x 4) (x 12) (x 4) (x 4))
def jumpC :=
  let u := add (add (power (x 4) 2) (power (x 12) 2)) (c 1)
  mul (mul (c 96) (mul (power (x 4) 2) (x 12))) u

theorem jump_c_bound : good jumpW flat 5 0 rowC = true := by decide +kernel

theorem jump_c_check : check jumpModel 39 (top jumpW flat 5 0 rowC) jumpC = true := by
  decide +kernel

def lastW := weight 1 1 0
def lastV := weight 0 0 1

def lastModel (i : ℕ) :=
  if i = 0 then c 2 else if i = 19 then zeroF else
    nominal zeroF (x 19) (c 1) (x 19) (mul (x 19) (x 4)) i

def lastC :=
  mul (mul (c (-24)) (x 4)) (mul (add (x 4) (c 2)) (add (x 4) (c 3)))

theorem last_c_bound : ends lastW lastV 4 1 1 rowC = true := by decide +kernel

theorem last_c_check : checked lastModel (top lastW lastV 4 1 rowC) lastC = true := by
  decide +kernel

end QS.PressurePlace.Face
