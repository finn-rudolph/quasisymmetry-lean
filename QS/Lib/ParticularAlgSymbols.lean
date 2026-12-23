module

public import QS.Lib.ParticularAlgTerm
public import QS.Lib.ParticularAlgRows
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Two highest coefficients in the independent variable X and the
singular part of the X-independent coefficient of 3Q₂. The identities
are checked against the entire input rows, with shear and B₀₃ included.
No new coefficient tables. -/

@[expose] public section

namespace QS.ParticularAlg.Symbols

open Cert RowLift Rows

noncomputable section

/-- Small expressions for the identities to check. -/
inductive Form
  | v (i : ℕ)
  | num (c : ℤ)
  | add (p q : Form)
  | sub (p q : Form)
  | mul (p q : Form)

namespace Form

def sq (p : Form) := p.mul p
def scale (n : ℤ) (p : Form) := (num n).mul p

def poly : Form → CPoly
  | v i => [(1, 256 ^ i)]
  | num c => [(c, 0)]
  | add p q => addP p.poly q.poly
  | sub p q => addP p.poly (negP q.poly)
  | mul p q => mulP p.poly q.poly

def ok : Form → Bool
  | v _ | num _ => true
  | add p q | sub p q => p.ok && q.ok
  | mul p q => p.ok && q.ok && noCarry (orAll p.poly) (orAll q.poly)

variable {A : Type*} [CommRing A]

def value (x : ℕ → A) : Form → A
  | v i => x i
  | num c => c
  | add p q => value x p + value x q
  | sub p q => value x p - value x q
  | mul p q => value x p * value x q

theorem sound (p : Form) (x : ℕ → A) (h : p.ok = true) :
    eval x p.poly = value x p := by
  induction p with
  | v i => simp [poly, value, mono_unit]
  | num c => simp [poly, value, mono_zero]
  | add p q hp hq =>
    simp only [ok, Bool.and_eq_true] at h
    rw [poly, eval_addP, hp h.1, hq h.2, value]
  | sub p q hp hq =>
    simp only [ok, Bool.and_eq_true] at h
    rw [poly, eval_addP, eval_negP, hp h.1, hq h.2, value, sub_eq_add_neg]
  | mul p q hp hq =>
    simp only [ok, Bool.and_eq_true] at h
    rw [poly, eval_mulP _ _ _ h.2, hp h.1.1, hq h.1.2, value]

def checks (p : Form) (r : CPoly) : Bool := p.ok && isNil (addP r (negP p.poly))

theorem checked {p : Form} {r : CPoly} (x : ℕ → A) (h : p.checks r = true) :
    eval x r = value x p := by
  simp only [checks, Bool.and_eq_true] at h
  have he := congrArg (eval x) (isNil_eq_true h.2)
  rw [eval_addP, eval_negP, eval_nil, p.sound x h.1, ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

end Form

open Form

/-- X and first jets have weight one, second jets two, third jets three. -/
def weight : ℕ → ℕ
  | 4 | 6 | 13 => 1
  | 7 | 14 => 2
  | 8 | 15 => 3
  | _ => 0

def slots : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15,
  19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]

def angularRow := addP jet_C_0 correction

def profile := sub (add (sub (num 2) (scale 4 (v 25))) (scale 2 (v 27))) (v 37)

/-- 8(p₁²+p p₂ + T₁²+T T₂) − 4X(p p₁ + T T₁) + d k² X². -/
def radialTop : Form :=
  add (sub (scale 8 (add (add (v 6).sq ((v 5).mul (v 7))) (add (v 13).sq ((v 12).mul (v 14)))))
    (scale 4 (mul (v 4) (add (mul (v 5) (v 6)) (mul (v 12) (v 13))))))
    (mul (mul profile (v 0).sq) (v 4).sq)

/-- The cubic in the reduced angular row. -/
def angularTop : Form :=
  add (scale 60 (add
      (mul (v 4).sq (sub (mul (v 6) (v 12)) (mul (v 5) (v 13))))
      (mul (v 4) (sub (mul (v 7) (v 12)) (mul (v 5) (v 14))))))
    (scale 24 (sub (sub (add (mul (v 8) (v 12)) (mul (v 7) (v 13)))
      (mul (v 6) (v 14))) (mul (v 5) (v 15))))

theorem radial_fits : Weight.fits weight 2 jet_Q2_0 = true := by decide +kernel
theorem angular_fits : Weight.fits weight 3 angularRow = true := by decide +kernel
theorem radial_slots : suppOk slots 39 (orAll jet_Q2_0) = true := by decide +kernel
theorem angular_slots : suppOk slots 39 (orAll angularRow) = true := by decide +kernel
theorem radial_check : radialTop.checks (Weight.top weight 2 jet_Q2_0) = true := by decide +kernel
theorem angular_check : angularTop.checks (Weight.top weight 3 angularRow) = true := by decide +kernel

/-- The k⁻² terms without n²d can be grouped as p A + T B. -/
def common := add (scale (-12) (mul (v 2) (v 12))) (scale (-8) (mul (v 2) (v 35)))

def first := sub (sub (mul common (v 5)) (scale 4 (mul (v 2) (v 13))))
  (scale 12 (mul (v 2) (v 26)))

def second := add (mul common (v 12)) (scale 4 (mul (v 2) (add (v 35).sq (v 6))))

def singular : Form :=
  add (add (scale 8 (add (mul (v 5) (v 7)) (mul (v 12) (v 14))))
    (scale 8 (mul (mul (v 1).sq.sq (v 2).sq) (add (v 5).sq (v 12).sq))))
    (mul (v 1).sq (add (add (mul (v 2).sq profile) (mul (v 5) first)) (mul (v 12) second)))

def remainder := addP jet_Q2_0 (negP singular.poly)

def regularSlots : List ℕ := [0, 2, 4, 5, 6, 12, 13, 19, 20, 25, 26, 27, 35, 37]

theorem first_regular : suppOk regularSlots 39 (orAll first.poly) = true := by decide +kernel
theorem second_regular : suppOk regularSlots 39 (orAll second.poly) = true := by decide +kernel
theorem rest_regular : suppOk regularSlots 39 (orAll remainder) = true := by decide +kernel

def dval (x : ℕ → Germ) : Germ := 2 - 4 * x 25 + 2 * x 27 - x 37

theorem radial_eq (x : ℕ → Germ) :
    eval x (Weight.top weight 2 jet_Q2_0) =
      8 * ((x 6 ^ 2 + x 5 * x 7) + (x 13 ^ 2 + x 12 * x 14)) -
      4 * (x 4 * (x 5 * x 6 + x 12 * x 13)) + dval x * x 0 ^ 2 * x 4 ^ 2 := by
  rw [checked x radial_check]
  simp only [radialTop, profile, scale, Form.sq, value, dval, pow_two]
  push_cast
  rfl

theorem angular_eq (x : ℕ → Germ) :
    eval x (Weight.top weight 3 angularRow) =
      60 * (x 4 ^ 2 * (x 6 * x 12 - x 5 * x 13) + x 4 * (x 7 * x 12 - x 5 * x 14)) +
      24 * ((x 8 * x 12 + x 7 * x 13 - x 6 * x 14) - x 5 * x 15) := by
  rw [checked x angular_check]
  simp only [angularTop, scale, Form.sq, value, pow_two]
  push_cast
  rfl

theorem singular_eq (x : ℕ → Germ) :
    eval x jet_Q2_0 =
      8 * (x 5 * x 7 + x 12 * x 14) +
      8 * (x 1 ^ 4 * x 2 ^ 2 * (x 5 ^ 2 + x 12 ^ 2)) +
      x 1 ^ 2 * (x 2 ^ 2 * dval x + x 5 * eval x first.poly + x 12 * eval x second.poly) +
      eval x remainder := by
  have h : eval x jet_Q2_0 = eval x singular.poly + eval x remainder := by
    rw [remainder, eval_addP, eval_negP]
    ring
  rw [h, sound singular x (by decide +kernel), sound first x (by decide +kernel),
    sound second x (by decide +kernel)]
  simp only [singular, profile, scale, Form.sq, value, dval]
  push_cast
  ring

end

end QS.ParticularAlg.Symbols
