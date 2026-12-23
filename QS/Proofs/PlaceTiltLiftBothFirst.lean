module

public import QS.Proofs.PlaceTiltLiftBothLeading

/-! Order one of K. We use M and N alone for compatibility. In N
we isolate the multiple of Q and the multiple of M first. The remaining
combination contains only one profile sum G, just as in C. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

open Formula Cert Face Rows
noncomputable section

def atOne := shape first alpha spin prev₁ prev₂ (Bounded.elim (c 1)) firstPar

def rules₁ : List Rule := ⟨20,1,1,86856,3⟩ :: checks

def n := x 2
def s := x 18
def W := mul n (x 35)
def T := mul (sqF n) (x 26)
def X := mul n (x 10)
def Y := mul s (mul n (x 13))
def K := subF (x 25) I.gap
def G :=
  let r := sc 3 (mul (x 32) (x 3))
  let p := add (sc 8 (sqF I.gap)) (sc 4 (x 30))
  add (subF (add r p) (sqF (x 26))) (sc 3 K)

def q₁ := add (subF (sc 11133 Y) (sc 172056 X)) (sc 28952 T)
def c₁ :=
  let a := add (sc (-115808) G) (add (sc 7527520 W) (c 96022927))
  let b := subF (sc 5877888 X) (sc 2084544 T)
  add (mul s a) (add (mul (sqF s) b) (sc 30317148 Y))
def m₁ :=
  let a := add (sc (-429763488) G) (sc 716272480 K)
  let b := add (sc 20306324808 W) (c 371472338237)
  let u := subF (sc 87492457061 Y) (sc 1085864017800 X)
  let v := mul (subF (c 400952136816) (sc 15087929472 I.gap)) T
  add (mul s (add a b)) (add u v)
def n₁ :=
  let a := add (sc 70194703040 W) (c 950242885592)
  let b := add (sc 2276295499016 T) (subF (sc 960272376447 Y) (sc 13587989623368 X))
  let q := mul (subF I.gap (sc 2 W)) q₁
  add (sc (-3438107904) (mul G s)) (sc 3 (add (add (mul s a) b)
    (add (sc 8 m₁) (sc 4169088 q))))

theorem q_one : Rule.check rules₁ (subF (sc 14476 (mul n (atOne.row 4 rowQ)))
    (sc 3 (mul alpha q₁))) = true := by decide +kernel
theorem c_one : Rule.check rules₁ (subF (sc 3352873216 (mul s (mul n (atOne.row 5 rowC))))
    (sc 11133 c₁)) = true := by decide +kernel
theorem m_one : Rule.check rules₁ (subF (sc 838218304 (mul n (atOne.row 4 leanM)))
    (sc 9 (mul alpha m₁))) = true := by decide +kernel
theorem n_one : Rule.check rules₁ (subF (sc 48536192674816 (mul n (atOne.row 7 fullN)))
    (sc 11133 n₁)) = true := by decide +kernel

end
end QS.PressurePlace.LiftJet.Line.Both
