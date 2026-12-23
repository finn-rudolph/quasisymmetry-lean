module

public import QS.Lib.IndependentClockExclusionSeriesRoot

/-! First-order speed and the three second-order equations. The
constant spin and the constant tilt vanish in this branch. -/

@[expose] public section

namespace QS.ClockExclusion.Series.Initial

open ActiveClock Packed

noncomputable section

def corrections : List (ℕ × Packed) :=
  [(40,empty),(48,neg (plus (sq (v 39)) (sq (v 2))))]

def d := plus (plus (plus (Packed.const 2) (times (Packed.const (-4)) (v 25)))
  (times (Packed.const 2) (v 27))) (neg (v 37))

def e := plus (v 27) (neg (v 25))

def cofactor := plus (plus (times (Packed.const 192) d) (times (Packed.const 576) e))
  (plus (times (Packed.const (-832)) (times (v 2) (v 35))) (Packed.const (-388)))

def qForm := times (Packed.const (-2)) (plus
  (times (times (times (Packed.const 12) (v 26)) (v 2)) (v 39))
  (plus (times (plus (times (Packed.const 2) d) (Packed.const 8)) (sq (v 39)))
    (times (plus (times (Packed.const 2) d)
      (plus (times (Packed.const (-12)) e) (Packed.const (-3)))) (sq (v 2)))))

def difference := plus (N 2) (neg (times cofactor (Q 2)))
def tiltForm := times (Packed.const (-2304))
  (plus (times (Packed.const 2) (sq (v 39))) (sq (v 2)))

theorem q_two : check (reduce (Q 2) corrections) qForm = true := by decide +kernel

theorem c_two : check (reduce (CRow 2) corrections)
    (times (Packed.const 48) (v 50)) = true := by decide +kernel

theorem n_one : check (reduce (N 1) []) (times (Packed.const (-11520)) (v 40)) = true := by
  decide +kernel

theorem n_two : check (reduce difference corrections) tiltForm = true := by decide +kernel

end
end QS.ClockExclusion.Series.Initial
