module

public import QS.Proofs.AlgFastBranchM
public import QS.Lib.ParticularPlaceSubstitute
import QS.Lib.CertSum

/-! Third row certificate. Separate the two top inverse-curvature
bands and the exceptional term with positive curvature power.
Among the remaining monomials only the x-independent part at
weight four is needed. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.MTest

open RowLift Cert Symbols Symbols.Form Rows

noncomputable section

def degree (i : ℕ) := if i = 0 then 0 else Tests.weight i

def remove (j : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) [] (fun t _ a => (t.1,Nat.sub t.2 j) :: a) p

def band (n : ℕ) := remove 512 (Weight.top degree n jet_M_0)

def factor (i n : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) [] (fun t _ a =>
    bif Nat.ble n (digit t.2 i) then (t.1,Nat.sub t.2 (Nat.mul n (Nat.pow 256 i))) :: a
    else a) p

def sigma := mul (v 3)
  (add (mul (v 26) (sub (sub (scale 72 (v 25)) (scale 90 (v 27))) (scale 9 (v 37))))
    (scale 36 (sub (v 31) (v 29))))

def rem4 :=
  let p := v 5
  let t := v 12
  let a := v 6
  add (add (scale 36 (mul (v 0).sq p.sq)) (scale (-84) a.sq))
    (add (sub (scale 420 (mul a High.normF)) (scale 36 High.secondF))
      (add (scale 216 (mul (v 13) (mul p t)))
        (mul p.sq (add (scale 48 p.sq) (scale 432 t.sq)))))

def head := add rem4 (mul (mul (v 0).sq (mul (v 4).sq (v 4))) sigma)

def bandSum := addP (band 5) (band 6)
def ki2 := (v 1).sq
def raw := addP (addP Mrow (negP head.poly)) (negP (mulP ki2.poly bandSum))
def invRaw := factor 1 2 raw
def both := factor 0 2 invRaw
def inv := addP invRaw (negP (mulP High.k₂.poly both))
def rest := addP raw (negP (mulP ki2.poly invRaw))
def tilt := factor 4 1 rest
def tail := addP rest (negP (mulP (v 4).poly tilt))

def safe (p : Form) (b : CPoly) :=
  noCarry (orAll p.poly) (orAll b)

def ok (n : ℕ) (p : CPoly) :=
  LowRow.fits n p && suppOk Symbols.slots 39 (orAll p)

theorem head_ok : head.ok = true := by decide +kernel
theorem band_safe : safe ki2 bandSum = true := by decide +kernel
theorem both_safe : safe High.k₂ both = true := by decide +kernel
theorem inv_safe : safe ki2 invRaw = true := by decide +kernel
theorem tilt_safe : safe (v 4) tilt = true := by decide +kernel

theorem both_ok : ok 3 both = true := by decide +kernel
theorem inv_ok : ok 4 inv = true := by decide +kernel
theorem tilt_ok : ok 3 tilt = true := by decide +kernel
theorem tail_ok : ok 3 tail = true := by decide +kernel

theorem inv_eq (z : ℕ → Germ) :
    Cert.eval z invRaw = Cert.eval z inv + z 0^2*Cert.eval z both := by
  rw [inv,eval_addP,eval_negP,eval_mulP _ _ _ both_safe,Form.sound High.k₂ _ (by decide +kernel),
    High.k₂,Form.sq,Form.value,Form.value,pow_two]
  ring

theorem split {z : ℕ → Germ} (he : Cert.eval z Mrow = 0) :
    Form.value z head + z 1^2*(Cert.eval z (band 5)+Cert.eval z (band 6)) +
      z 1^2*Cert.eval z invRaw + z 4*Cert.eval z tilt + Cert.eval z tail = 0 := by
  have ht : Cert.eval z tail = Cert.eval z rest - z 4*Cert.eval z tilt := by
    rw [tail,eval_addP,eval_negP,eval_mulP _ _ _ tilt_safe,
      Form.sound (v 4) _ (by decide),sub_eq_add_neg]; rfl
  have hi : Cert.eval z rest = Cert.eval z raw - z 1^2*Cert.eval z invRaw := by
    rw [rest,eval_addP,eval_negP,eval_mulP _ _ _ inv_safe,
      Form.sound ki2 _ (by decide +kernel),ki2,Form.sq,Form.value,Form.value,
      sub_eq_add_neg,pow_two]
  have hb : Cert.eval z raw = -Form.value z head -
      z 1^2*(Cert.eval z (band 5)+Cert.eval z (band 6)) := by
    rw [raw,eval_addP,eval_negP,eval_mulP _ _ _ band_safe,
      Form.sound ki2 _ (by decide +kernel),ki2,Form.sq,Form.value,Form.value,
      eval_addP,eval_negP,Form.sound _ _ head_ok,he,zero_add,bandSum,eval_addP,
      sub_eq_add_neg,pow_two]
  rw [ht,hi,hb]
  ring

end

end QS.ParticularAlg.Fast.Branch.MTest
