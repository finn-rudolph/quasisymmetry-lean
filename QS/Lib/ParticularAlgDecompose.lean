module

public import QS.Lib.ParticularAlgSymbols
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Regroup the reduced angular row in the simultaneous pole chart.
The seven temporary entries are G, DG/2, D²G/2, J, DJ, D²J
and the squared speed. Their values are identities in raw jets. -/

@[expose] public section

namespace QS.ParticularAlg.Joint

open Cert RowLift Symbols Form

noncomputable section

def wt : ℕ → ℕ
  | 4 => 1
  | 5 | 12 | 10 | 16 => 2
  | 6 | 13 | 11 | 17 | 23 => 4
  | 7 | 14 | 18 => 6
  | 8 | 15 => 8
  | _ => 0

def plug (u : ℕ → Form) : Form → Form
  | .v i => u i
  | .num c => num c
  | .add p q => add (plug u p) (plug u q)
  | .sub p q => sub (plug u p) (plug u q)
  | .mul p q => mul (plug u p) (plug u q)

theorem plug_eval (u : ℕ → Form) (a : ℕ → Germ) (p : Form) :
    value a (plug u p) = value (fun i => value a (u i)) p := by
  induction p <;> simp_all only [plug, value]

def regroup : ℕ → Form
  | 9 => add (v 5).sq (v 12).sq
  | 10 => add (mul (v 5) (v 6)) (mul (v 12) (v 13))
  | 11 => add (add (v 6).sq (v 13).sq) (add (mul (v 5) (v 7)) (mul (v 12) (v 14)))
  | 16 => sub (mul (v 5) (v 13)) (mul (v 12) (v 6))
  | 17 => sub (mul (v 5) (v 14)) (mul (v 12) (v 7))
  | 18 => sub (add (mul (v 5) (v 15)) (mul (v 6) (v 14)))
      (add (mul (v 12) (v 8)) (mul (v 13) (v 7)))
  | 23 => add (v 6).sq (v 13).sq
  | i => v i

def collect (a : ℕ → Germ) (i : ℕ) := value a (regroup i)

def sumF : List Form → Form
  | [] => num 0
  | p :: l => l.foldl add p

def headF : Form :=
  let p := v 5
  let t := v 12
  let g := v 9
  sumF [
    scale (-192) (mul (mul p t) (v 10)), scale 144 (mul t (v 11)),
    scale (-48) (mul (v 10) (v 13)), scale (-48) (mul g (v 14)), scale (-24) (v 18),
    mul (v 0).sq (sumF [scale 48 (mul p.sq t), scale 48 (mul (v 6) t),
      scale 12 (mul p (v 13)), scale (-6) (v 14)])]

def tailF : Form :=
  let x := v 4
  let p := v 5
  let t := v 12
  let g := v 9
  let a := v 10
  let j := v 16
  let n := v 2
  let h := (v 1).sq
  let nh := mul n h
  let i := v 35
  let e := mul (v 3) (v 27)
  let w := mul (v 3) (v 37)
  let z := add (scale 2 (add e i)) w
  sumF [
    mul x (sumF [
      scale (-48) (mul (mul p t) g), scale (-120) (mul t a),
      scale (-84) (mul g (v 13)), scale (-60) (v 17)]),
    mul nh (sumF [
      scale 312 (mul p.sq g), scale (-264) (mul t.sq g), scale (-568) (mul p a),
      scale 84 (mul g (v 6)), scale 116 (v 11), scale (-24) (v 23)]),
    scale (-60) (mul x.sq (add (mul t g) j)),
    scale 24 (mul z (sub (v 11) (scale 2 (mul p a)))),
    mul (mul nh x) (add (scale (-676) (mul p g)) (scale 764 a)),
    scale (-12) (mul (mul x z) (add (mul p g) a)),
    scale (-192) (mul (mul x i) a),
    scale 648 (mul (mul nh x.sq) g),
    scale (-120) (mul (mul x.sq i) g),
    scale (-72) (mul a (v 26)),
    mul (mul t g) (sumF [
      scale 12 n.sq, scale 792 nh.sq, scale (-72) (mul h (v 27)),
      scale (-408) (mul nh i), scale (-36) (mul h (v 37))]),
    mul j (sumF [
      scale (-24) n.sq, scale 176 nh.sq, scale (-24) (mul h (v 27)),
      scale (-72) (mul nh i), scale (-12) (mul h (v 37))])]

def expanded := plug regroup (add headF tailF)

def smallRaw := addP angularRow (negP expanded.poly)

theorem expansion_ok : expanded.ok = true := by decide +kernel
theorem raw_bound : Weight.fits wt 5 smallRaw = true := by decide +kernel
theorem tail_ok : tailF.ok = true := by decide +kernel
theorem tail_bound : Weight.fits wt 5 tailF.poly = true := by decide +kernel

def leading (a : ℕ → Germ) :=
  -192*a 5*a 12*a 10 + 144*a 12*a 11 - 48*a 10*a 13 - 48*a 9*a 14 - 24*a 18 +
    a 0^2*(48*a 5^2*a 12 + 48*a 6*a 12 + 12*a 5*a 13 - 6*a 14)

theorem head_value (a : ℕ → Germ) : value a headF = leading a := by
  simp only [leading, headF, sumF, List.foldl, value, scale, Form.sq]
  push_cast
  ring

theorem decompose (a : ℕ → Germ) :
    eval a angularRow = leading (collect a) + eval (collect a) tailF.poly + eval a smallRaw := by
  rw [smallRaw, eval_addP, eval_negP, sound _ _ expansion_ok, sound _ _ tail_ok,
    expanded, plug_eval, value, head_value]
  unfold collect
  ring

end

end QS.ParticularAlg.Joint
