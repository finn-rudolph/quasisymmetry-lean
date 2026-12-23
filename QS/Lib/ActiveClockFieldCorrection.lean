module

public import QS.Lib.ActiveClockFieldDirectionCheck

/-! First-order specialization in the square-zero quotient by e².
The rule for T times a frame slot removes terms containing T² before
a large substitution is made. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Packed RowLift

noncomputable section

def shortRules := [rT,rJ,rJ,rK,rK,rN,rG,rG,rG]

def changes : List (ℕ × Packed) :=
  [(40, const 1), (41, plus (neg J) (times T W₁)), (42, plus (times (const 2) J) (times T S₁))]

def first (q : Packed) (n : ℕ) :=
  plus (piece q (n+1)) (times T (piece q n))

def shifted (q : Packed) (n : ℕ) :=
  ((first q n).substs changes).rewriteAll shortRules

def shortRule (i : ℕ) (p : Packed) : Rule :=
  ⟨1, [50,i], (times T p).rewriteBy rT⟩

def trim (p : Packed) (i : ℕ) (q : Packed) :=
  let r := shortRule i q
  (((p.rewriteBy r).rewriteBy r).subst i q).rewriteAll shortRules

def trim3 (q : Packed) :=
  let a := trim q 46 (shifted DL 1)
  let b := trim a 45 (shifted B 1)
  trim b 44 (shifted L 0)

def trim5 (q : Packed) :=
  let a := trim q 48 (shifted DDL 2)
  trim3 (trim a 47 (shifted DB 2))

def kZ := times (sq (v 0)) Z

def L₂ := plus (plus (prod [const (-12), kZ, U]) (neg (times J N)))
  (plus (v 4) (times (const 4) (v 5)))

def S₄ := plus (prod [const 24, kZ, J, U])
  (plus (times (const (-4)) (v 12)) (plus (prod [const (-4), J, v 5])
    (plus (prod [const (-2), J, v 4]) (times (const (-2)) N))))

def W₁₂₈ := plus (prod [const (-264), kZ, J, U])
  (plus (times (const (-80)) (v 12)) (plus (prod [const 24, J, v 5])
    (plus (prod [const 164, J, v 4]) (plus (times (const 204) N) (times (const (-48)) (v 35))))))

def slopeS := plus (times (const 4) N)
  (plus (prod [const 8, J, v 4]) (plus (prod [const (-12), J, v 5])
    (plus (times (const 24) (v 12))
      (times kZ (plus (prod [const (-60), J, v 5]) (times (const 12) (v 12)))))))

def sErr := plus (times (const 4) S₁) (neg S₄)
def wErr := plus (times (const 128) W₁) (neg W₁₂₈)

def mTarget := prod [T, F, J, sErr]
def vTarget := prod [T, F, plus (times slopeS sErr) (prod [const (-2), J, U, wErr])]

theorem correction_L :
    certified (prod [T, const 2, shifted L 0]) (times T L₂) shortRules = true := by
  decide +kernel

theorem correction_M :
    certified (trim3 (shifted M 3)) mTarget shortRules = true := by
  decide +kernel

end

end QS.ActiveClock.Polar
