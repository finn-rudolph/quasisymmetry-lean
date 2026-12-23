module

public import QS.Proofs.AngularHOneHorizon
public import QS.Proofs.AngularHOneResidues
public import QS.Proofs.AngularHOneTiltWeight
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Interpretation of the surviving coefficients on the signed tilt curve.
The first two rows themselves give the acceleration there before we
reduce their lower terms. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Bands

open Cert RowLift PressurePlace AngularHOne

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  (p : AngularHOne.Frame A) (D : Derivation ℂ A A) (J n : A) (d : ℕ → A)
  (r : Profile)

structure Linked : Prop where
  sq : J^2 = -1
  Z : algebraMap ℂ A r.Z = J*n
  I : algebraMap ℂ A r.I = J*d 35
  K : algebraMap ℂ A r.K = (d 35)^2-J*(3*d 26)
  aux : d 19 = 0
  profile : 2-algebraMap ℂ A r.d = 4*d 25-2*d 27+d 37

def coefficient (m : ℕ) (u : CPoly) := eval (slots p D J n d) (upper m u)

def ca := 4*p.l*n*(J*p.b+3*(-J*p.t))

def shape := 8*(D p.a+p.L*p.a+2*p.a^2)-16*p.a-4*p.x*(p.a+1)

def cs := -J*(p.l*n*(92*(p.a^2+(J*p.b)^2)+116*p.H D+84*p.L-568*p.a+
  764*p.x*p.a+(312-264*(-J*p.t)^2+648*p.x^2-676*p.x)) +
  ((6*d 35+d 3*(6*d 27+3*d 37))*shape p D - d 35*(192*p.a*p.x+120*p.x^2)))

def args : ℕ → A
  | 1 => p.l
  | 2 => n
  | 4 => p.x
  | 5 => p.a
  | 6 => J*p.b
  | 7 => p.H D
  | 8 => J*p.N
  | 12 => -J*p.t
  | i => d i

def cm := Formula.val (args p D J n d) (MTest.fiveExpr (.x 1))

variable {p D J n d r}

theorem slot_red (h : p.Core D) (J n : A) (d : ℕ → A) (i : ℕ) :
    p.reduce (slots p D J n d i) =
      (tiltMap i).val (fun j => p.reduce (slots p D J n d j)) := by
  match i with
  | 5 => simp [slots,tiltMap,Formula.val]
  | 6 => simp [slots,tiltMap,Formula.val,p.red_L]
  | 7 =>
    simp [slots,tiltMap,Formula.val,p.red_t,h.red_H,p.red_N]
    ring
  | 13 =>
    simp [slots,tiltMap,Formula.val,p.red_t,p.red_b,MTest.sc]
    ring
  | 14 =>
    simp [slots,tiltMap,Formula.val,p.red_t,h.red_H,p.red_N,MTest.sc]
    ring
  | 0 | 1 | 2 | 3 | 4 | 8 | 9 | 10 | 11 | 12 | _+15 => rfl

theorem redSign (p : AngularHOne.Frame A) (hj : J^2 = -1) : p.reduce J^2 = -1 := by
  rw [← map_pow,hj,map_neg,map_one]

theorem redTop (h : p.Core D) (hj : J^2 = -1) (n : A) (d : ℕ → A)
    {m : ℕ} {u : CPoly} {b : Formula} (e : residual (upper m u) b = true) :
    p.reduce (coefficient p D J n d m u) =
    b.val (fun j => p.reduce (slots p D J n d j)) := by
  unfold coefficient
  rw [mapEval]
  conv_lhs => rw [funext (slot_red h J n d)]
  apply onTilt _ e
  simp only [slots,map_mul,map_neg,p.red_t,mul_one,neg_sq,redSign p hj]

theorem qLaw (h : p.Core D) (e : Linked J n d r)
    (v : p.Compare (p.radial D r) (ca p J n) (-(coefficient p D J n d 1 q))) :
    p.proj (p.radial D r) = p.proj (p.qErr r) := by
  apply v.q
  · simp only [ca,AngularHOne.Frame.qC,e.Z,map_mul,map_neg,map_add,map_sub,map_ofNat,p.red_t]
    ring
  rw [map_neg,redTop h e.sq n d q_res]
  simp only [qr,res,Formula.val,MTest.sc,MTest.sq,slots,AngularHOne.Frame.qL,e.K,
    map_mul,map_sub,map_pow,map_neg,map_ofNat,p.red_t]
  push_cast
  ring

theorem redShape (h : p.Core D) : p.reduce (shape p D) = 0 := by
  simp only [shape,map_sub,map_one,map_ofNat,map_mul,map_pow,map_add,h.q,p.red_L]
  linear_combination -4*p.red_a

theorem sLaw (h : p.Core D) (e : Linked J n d r)
    (v : p.Compare (p.angular D r) (cs p D J n d) (-J*coefficient p D J n d 2 spin)) :
    p.proj (p.angular D r) = p.proj (p.spinErr r) := by
  apply v.s
  · simp only [cs,AngularHOne.Frame.sC,e.Z,e.I,map_mul,map_pow,map_neg,map_ofNat,
      map_add,map_sub,p.red_t,p.red_b,h.red_H,p.red_L,redShape h]
    simp only [mul_pow,neg_sq,redSign p e.sq]
    ring
  rw [map_mul,map_neg,redTop h e.sq n d spin_res]
  simp only [sr,Formula.val,MTest.sc,MTest.sq,MTest.sub,slots,AngularHOne.Frame.sL,e.K,
    map_mul,map_sub,map_pow,map_neg,map_ofNat,p.red_t]
  push_cast
  ring_nf
  rw [redSign p e.sq]
  ring

theorem redInv (h : p.Core D) (e : Linked J n d r) :
    p.reduce (coefficient p D J n d 3 MTest.inv) = p.reduce (p.mL r) := by
  rw [redTop h e.sq n d inv_res]
  simp only [mr,res,Formula.val,MTest.sc,MTest.sq,slots,AngularHOne.Frame.mL,e.K,
    map_mul,map_sub,map_pow,map_neg,map_ofNat,map_add,p.red_t]
  push_cast
  ring

theorem redFifth (h : p.Core D) (e : Linked J n d r) :
    p.reduce (cm p D J n d) = p.reduce (p.mC r) := by
  simp only [cm,args,MTest.fiveExpr,MTest.sc,MTest.sq,Formula.val,AngularHOne.Frame.mC,
    e.Z,e.I,map_mul,map_sub,map_add,map_neg,map_pow,map_intCast,map_ofNat,
    p.red_t,p.red_b,h.red_H,p.red_N]
  push_cast
  ring_nf
  simp only [show p.reduce J^3 = -p.reduce J by rw [pow_succ,redSign p e.sq]; ring,
    redSign p e.sq]
  linear_combination p.reduce J*p.reduce (d 3)*(192*p.reduce (d 27)+96*p.reduce (d 37))*p.red_a

theorem tiltLaw (p : AngularHOne.Frame A) (D : Derivation ℂ A A) (e : Linked J n d r) :
    ∃ b : A, p.x*coefficient p D J n d 2 MTest.tilt =
      p.shift D (2-algebraMap ℂ A r.d)+p.y*(1-p.t^2)*b := by
  refine ⟨p.x*eval (slots p D J n d) crossK,?_⟩
  rw [coefficient,onCross (slots p D J n d) rfl e.aux]
  simp only [tiltExpr,Formula.val,MTest.sc,MTest.sq,slots,AngularHOne.Frame.shift,e.profile]
  push_cast
  ring_nf
  rw [e.sq]
  ring

end
end QS.ParticularAlg.Fast.Branch.Bands
