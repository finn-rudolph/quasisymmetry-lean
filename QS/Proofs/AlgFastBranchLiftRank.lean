module

public import QS.Proofs.AlgFastBranchRank
public import QS.Proofs.AlgFastBranchMSpecial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The constant and linear parts of the third pressure polynomial
along the extra curve, after multiplication by 4(t+1)⁴. The
logarithmic rate then gives the first homogeneous relation on the
normal coordinates. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.Normal

noncomputable section

variable {R : Type} [CommRing R]

structure Null (x y a b s : R) : Prop where
  xx : x*x = 0
  xy : x*y = 0
  xa : x*a = 0
  xb : x*b = 0
  xs : x*s = 0
  yy : y*y = 0
  ya : y*a = 0
  yb : y*b = 0
  ys : y*s = 0
  aa : a*a = 0
  ab : a*b = 0
  «as» : a*s = 0
  bb : b*b = 0
  bs : b*s = 0
  ss : s*s = 0

def tangent : List Row :=
  [⟨-14784,-6720,-25728,7680,-2304⟩,⟨-34176,-14592,42624,8832,4224⟩,
   ⟨-9216,-8064,-105216,-16512,-6144⟩,⟨2304,-768,28416,-16896,-384⟩,
   ⟨-2496,-5184,-4224,0,0⟩,⟨8832,-7680,-9600,-1152,0⟩,⟨3456,-3072,0,-384,0⟩]

def baseVal (t : R) := 9984*(1-t^2)^3
def variation (t x a b : R) := (8*t-4)*b-6*a-(t+1)*x
def full (t x y a b s : R) := baseVal t + value t x y a b s tangent

variable {t x y a b s : R}

/-- The five normal components have square zero in pairs. -/
theorem Null.vanish (h : Null x y a b s) (p : List Row) :
    variation t x a b * value t x y a b s p = 0 := by
  induction p with
  | nil => simp [value]
  | cons r p ih =>
    rw [value,mul_add,mul_left_comm _ t,ih,mul_zero,add_zero,variation,dot]
    linear_combination (8*t-4)*((r.x:R)*h.xb+(r.y:R)*h.yb+(r.a:R)*h.ab+
        (r.b:R)*h.bb+(r.s:R)*h.bs) -
      6*((r.x:R)*h.xa+(r.y:R)*h.ya+(r.a:R)*h.aa+(r.b:R)*h.ab+(r.s:R)*h.«as») -
      (t+1)*((r.x:R)*h.xx+(r.y:R)*h.xy+(r.a:R)*h.xa+(r.b:R)*h.xb+(r.s:R)*h.xs)

-- Collect the derivative of the degree-six row and all its matrix products.
set_option maxHeartbeats 1000000 in
theorem identity (t x y a b s : R) :
    value t x y a b s (step tangent) - 48*t*value t x y a b s tangent +
      (12*t*b-2*variation t x a b)*baseVal t =
    384*value t x y a b s pressure := by
  simp only [tangent,pressure,step,matrix,add,shift,List.map_cons,List.map_nil,plus,scale,
    zero,value,dot,baseVal,variation]
  push_cast
  ring

variable [Algebra ℂ R] {D : Derivation ℂ R R}

theorem Flow.base (f : Flow D t x y a b s) :
    D (baseVal t) = (48*t+12*t*b)*baseVal t := by
  simp only [baseVal,pow_succ,pow_zero,one_mul,D.leibniz,map_sub,D.map_one_eq_zero,
    show D 9984 = 0 from D.map_natCast 9984,smul_eq_mul,f.dt]
  ring

theorem Flow.first (f : Flow D t x y a b s) (h : Null x y a b s)
    (he : D (full t x y a b s) = (48*t+2*variation t x a b)*full t x y a b s) :
    value t x y a b s pressure = 0 := by
  rw [full,map_add,f.base,f.differentiate] at he
  apply int_cancel (n := 384) (by decide)
  push_cast
  linear_combination he - identity t x y a b s + 2*h.vanish (t := t) tangent

end

end QS.ParticularAlg.Fast.Branch.Signed.Normal
