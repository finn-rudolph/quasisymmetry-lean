module

public import QS.Proofs.PlaceSpinLiftSpinCheck

/-! The two minors of Q with C and M suffice to exclude exponents
through 1/2. For the exceptional speed the same tests work through 3.
We keep all parameters in the variations, in particular b₁₁. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows

inductive Case where
  | full | slow | seven

noncomputable section

def Case.g : Case → ℤ
  | .full => 0
  | .slow => 1
  | .seven => -32

def Case.r : Case → Formula
  | .full => c (-1)
  | .slow => sc (-32) (x 17)
  | .seven => sc (-21) (x 17)

def Case.speed : Case → ℂ
  | .full => -1
  | .slow => -2/3
  | .seven => -7/16

def gap (r : Formula) :=
  add (add (add (sc 24 (x 17)) r) (mul (x 19) (x 26)))
    (mul (add (c 1) (sc 4 r)) (sqF (x 18)))

def params (r : Formula) (i : ℕ) :=
  if i = 27 then add (x 25) (gap r) else
  if i = 34 then mul (x 32) (sqF (x 3)) else x i

def jn := mul (x 19) (x 2)

def side (S : Spec) (r X P U : Formula) (q : ℕ → Formula) : Model :=
  let tilt : J := ⟨jn,c 0,c 0,J.prod jn X⟩
  let speed : J := ⟨mul jn r,c 0,c 0,J.prod jn (J.sum P (J.prod (c (-1)) X))⟩
  let spin : J := ⟨x 18,c 0,c 0,J.prod (x 18) U⟩
  ⟨S,tilt,speed,spin,0,q⟩

def pencil (r P U : Formula) :=
  side ⟨c 0,c 0,x 8,J.const (c 0)⟩ r (c 0) P U (params r)

def q (r P U : Formula) := (pencil r P U).row 2 rowQ
def cRow (r P U : Formula) := (pencil r P U).row 3 rowC
def mRow (r P U : Formula) := (pencil r P U).row 2 cleanM

theorem q_bound : Spec.goodRow (weight 1 0 1) 2 rowQ = true := by decide +kernel
theorem c_bound : Spec.goodRow (weight 1 0 1) 3 rowC = true := by decide +kernel
theorem m_bound : Spec.goodRow (weight 1 0 1) 2 cleanM = true := by decide +kernel

abbrev Row := Formula → Formula → Formula → Formula

def linear (r : Formula) (B : Row) :=
  subF (B r (x 10) (x 11)) (add (mul (x 10) (B r (c 1) (c 0))) (mul (x 11) (B r (c 0) (c 1))))

def minor (r : Formula) (B : Row) :=
  subF (mul (q r (c 1) (c 0)) (B r (c 0) (c 1))) (mul (q r (c 0) (c 1)) (B r (c 1) (c 0)))

def quad (a b d : ℤ) := add (add (sc a (sqF (x 8))) (sc b (x 8))) (c d)

def fullC :=
  add (quad 1 (-1) 0) (mul (sqF (x 18)) (add (quad 16 (-40) 30) (sc 12 (sqF (x 18)))))

def fullM :=
  add (quad (-3) 7 (-16)) (mul (sqF (x 18))
    (add (quad (-16) (-36) 22) (mul (sqF (x 18)) (quad 32 (-160) 92))))

def lin (a b : ℤ) := add (sc a (x 8)) (c b)

def Case.factor : Case → Formula
  | .full => lin 1 (-3)
  | .slow => lin 2 (-9)
  | .seven => lin 7 (-48)

def Case.C : Case → Formula
  | .full => fullC
  | .slow => quad 10 (-7) (-21)
  | .seven => mul (lin 7 (-9)) (lin 7 3)

def Case.M : Case → Formula
  | .full => mul (sqF (x 18)) fullM
  | .slow => quad 30 (-25) (-39)
  | .seven => quad 1813 7280 (-41232)

def Case.c₁ : Case → ℤ | .full => 6 | .slow => 27 | .seven => 16384
def Case.c₂ : Case → ℤ | .full => -72 | .slow => 72 | .seven => -72
def Case.m₁ : Case → ℤ | .full => 3 | .slow => 27 | .seven => 2097152
def Case.m₂ : Case → ℤ | .full => 72 | .slow => -144 | .seven => -36

def cTest (b : Case) := subF (sc b.c₁ (minor b.r cRow)) (sc b.c₂
  (mul (power (x 2) 4) (mul (x 18) (mul b.factor b.C))))

def mTest (b : Case) := subF (sc b.m₁ (minor b.r mRow)) (sc b.m₂
  (mul (power (x 2) 4) (mul b.factor b.M)))

theorem linearQ (b : Case) : check b.g (linear b.r q) = true := by cases b <;> decide +kernel
theorem linearC (b : Case) : check b.g (linear b.r cRow) = true := by cases b <;> decide +kernel
theorem linearM (b : Case) : check b.g (linear b.r mRow) = true := by cases b <;> decide +kernel
theorem minorC (b : Case) : check b.g (cTest b) = true := by cases b <;> decide +kernel
theorem minorM (b : Case) : check b.g (mTest b) = true := by cases b <;> decide +kernel

end
end QS.PressurePlace.LiftJet.Spin
