module

public import QS.Proofs.AlgFastBranchLowRow
import QS.Lib.CertSum

/-! High terms of Q₂ and the angular equation. Split off k²
from the lower terms before applying the even power bound. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.High

open RowLift Cert Symbols Symbols.Form

noncomputable section

def dotF := add (mul (v 5) (v 6)) (mul (v 12) (v 13))
def crossF := sub (mul (v 5) (v 13)) (mul (v 12) (v 6))
def normF := add (v 5).sq (v 12).sq
def secondF := add (mul (v 5) (v 7)) (mul (v 12) (v 14))
def skewF := sub (mul (v 5) (v 14)) (mul (v 12) (v 7))
def speedF := add (v 6).sq (v 13).sq
def shape := sub (sub (scale 8 (add speedF secondF)) (scale 16 (mul (v 5) dotF)))
  (scale 4 (mul (v 4) (add dotF (mul (v 5) normF))))
def q : Form := add shape (sub
  (mul (v 0).sq (add (sub (scale 2 (v 6)) (scale 6 (mul (v 5) (v 4))))
    (mul Symbols.profile (v 4).sq)))
  (scale 4 (mul (mul (v 1).sq (v 2)) (add crossF (scale 3 (mul (v 12) normF))))))

def kPart :=
  let t := v 12
  let p := v 5
  let x := v 4
  mul (v 0).sq (add
    (add (scale 18 (mul (mul Symbols.profile t) x.sq))
      (scale 48 (mul t (add p.sq (v 6)))))
    (sub (sub (sub (scale 12 (mul p (v 13))) (scale 6 (mul x (v 13))))
      (scale 6 (v 14))) (scale 132 (mul (mul p t) x))))

def cPart :=
  let t := v 12
  let p := v 5
  let x := v 4
  let a := add (scale 24 (sub (mul t (v 8)) (mul p (v 15))))
    (scale 24 (sub (mul (v 13) (v 7)) (mul (v 6) (v 14))))
  let b := sub (scale 96 (mul t (add speedF secondF)))
    (scale 48 (add (mul (v 6) crossF) (mul p skewF)))
  let c := add (scale 192 (mul (mul p t) dotF))
    (mul x (add (scale 120 (mul t dotF)) (scale 84 (mul normF (v 13)))))
  let d := scale 60 (add (mul crossF x.sq) (mul skewF x))
  let e := mul (mul normF t) (add (scale 48 (mul p x)) (scale 60 x.sq))
  sub (add a b) (add c (add d e))

def iPart :=
  let p := v 5
  let x := v 4
  let r := add (scale 92 speedF) (scale 116 secondF)
  let a := sub (scale 84 (mul normF (v 6))) (scale 568 (mul p dotF))
  let b := scale 764 (mul x dotF)
  let c := sub (scale 312 p.sq) (scale 264 (v 12).sq)
  let d := sub (scale 648 x.sq) (scale 676 (mul p x))
  mul (mul (v 1).sq (v 2)) (add (add r a) (add b (mul (add c d) normF)))

def pPart := sub (mul (add (scale 6 (v 35)) (mul (v 3)
    (add (scale 6 (v 27)) (scale 3 (v 37))))) shape)
  (mul (v 35) (add (scale 192 (mul dotF (v 4))) (scale 120 (mul normF (v 4).sq))))

def c := add (add kPart cPart) (add iPart pPart)

def k₂ := (v 0).sq

def lowK (r : CPoly) (h : Form) : CPoly :=
  List.rec (motive := fun _ => CPoly) [] (fun t _ a =>
    if digit t.2 0 = 2 then (t.1,Nat.sub t.2 2) :: a else a)
    (addP r (negP h.poly))

def low (r : CPoly) (h : Form) : CPoly :=
  addP (addP r (negP h.poly)) (negP (mulP k₂.poly (lowK r h)))

def ok (r : CPoly) (h : Form) (L : List ℕ) (n : ℕ) : Bool :=
  h.ok && noCarry (orAll k₂.poly) (orAll (lowK r h)) &&
  LowRow.fits n (lowK r h) && suppOk L 39 (orAll (lowK r h)) &&
  LowRow.fits (n+1) (low r h) && suppOk L 39 (orAll (low r h))

theorem q_ok : ok jet_Q2_0 q Tests.qSlots 1 = true := by decide +kernel
theorem c_ok : ok angularRow c Tests.cSlots 2 = true := by decide +kernel

variable {w : Polar} (u : Signed w)

/-- On the chart, R = U(cA+ℓB), where U=1+v². The factor
U cancels the same factor from the two leading weights. -/
theorem reduce {r : CPoly} {h : Form} {d : ℕ → ℂ} {n : ℕ} {L : List ℕ}
    (ho : ok r h L n = true)
    (hs : ∀ i ∈ L, LowRow.slots u.horizon w.c (w.input d) i)
    (hr : Cert.eval (w.input d) r = 0)
    {e : Germ} (he : w.c^(n+3) * Form.value (w.input d) h = (1+w.v^2)*e) :
    ∃ a ∈ u.horizon, ∃ b ∈ u.horizon, e = w.c*a+w.ell*b := by
  simp only [ok,Bool.and_eq_true] at ho
  have hk := LowRow.regular (A := u.horizon) (c := w.c)
    u.c₀.property ho.1.1.1.2 ho.1.1.2 hs
  have hl := LowRow.regular (A := u.horizon) (c := w.c) u.c₀.property ho.1.2 ho.2 hs
  let x := w.input d
  have eq : Cert.eval x (low r h) = -Form.value x h-w.k^2*Cert.eval x (lowK r h) := by
    rw [low,eval_addP,eval_addP,eval_negP,eval_negP,eval_mulP _ _ _ ho.1.1.1.1.2,
      Form.sound _ _ ho.1.1.1.1.1,Form.sound k₂ _ (by decide +kernel),hr]
    change 0 + -Form.value x h + -(w.k*w.k*_) = _
    rw [zero_add,← pow_two,sub_eq_add_neg]
  refine ⟨_,neg_mem (mul_mem u.y₀.property hk),_,neg_mem (mul_mem u.y₀.property hl),?_⟩
  have hu : 1+w.v^2 ≠ 0 := by
    intro hz
    have hh := w.rq u.hp
    rw [hz,mul_zero,mul_zero] at hh
    exact zero_ne_one hh
  have hc : w.ell * (w.Y*(1+w.v^2)) = w.c^2 := by
    change w.ell * w.coef = _
    rw [← w.coefficient u.hp,Polar.ell]
    have hn := w.hk.ne_zero
    field_simp
  apply mul_left_cancel₀ hu
  have hv : w.c^2*w.k^2 = w.Y*(1+w.v^2) := w.coefficient u.hp
  rw [eq,show u.y₀.val = w.Y from rfl]
  linear_combination -he - w.c^(n+1)*Cert.eval x (lowK r h)*hv -
    w.c^(n+1)*(Form.value x h+w.k^2*Cert.eval x (lowK r h))*hc

end

end QS.ParticularAlg.Fast.Branch.High
