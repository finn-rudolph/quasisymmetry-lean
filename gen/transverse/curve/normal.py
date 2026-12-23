from output import OUT
from jacobian import *
A=speed
def pol(f):
    f=sp.Poly(f,w,domain=sp.ZZ)
    return str(f.as_expr()).replace('**','^')
def mv(i):
    return ' +\n      '.join('('+pol(12*V[i,j])+') * x '+str(j) for j in range(5) if V[i,j])
def eq(i):
    return f'''  rate{i} : D (x {i}) =
      {mv(i)} - k * x {i}
'''
dest=OUT/'TransverseAlgNormal.lean'
src='''module

public import QS.Proofs.TransverseAlgJacobian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Propagate just the first normal equation by the
linearized field. A common scalar k from the choice of scale is free.
-/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Conic

open QS.MomentField Matrix

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

/-- Multiply the derivation D/p by 6(w²+4w−14)². The transverse
coordinates are x,a, the changes of b,s at fixed t, and z. -/
structure Normal (w : F) (D : F → F) (k : F) (x : Fin 5 → F) : Prop where
  der : IsRealDeriv D
  speed : D w = '''+pol(12*A)+'''
'''+''.join(eq(i) for i in range(5))+'''  vector : x ≠ 0
  first : (jacobian w *ᵥ x) 0 = 0

namespace Normal

variable {w k : F} {D : F → F} {x : Fin 5 → F} (a : Normal w D k x)
include a

theorem power (n : ℕ) : D (w^n) = (n:F) * w^(n-1) * D w := by
  cases n with
  | zero => simp [a.der.one]
  | succ n => simpa using a.der.pow w n

-- Same derivative rules for all four rows, including sparse rows.
set_option linter.unusedSimpArgs false

'''
for i in range(4):
    src+=f'''set_option maxHeartbeats 3000000 in -- differentiate one polynomial row
theorem next{i} (p : (jacobian w *ᵥ x) {i} = 0) : (jacobian w *ᵥ x) {i+1} = 0 := by
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,jacobian,testPoint,rest] at p ⊢
  have t := congrArg D p
  simp only [a.der.add,a.der.mul,a.der.sub,a.der.neg,a.der.ofNat,a.der.one,
    a.der.zero,a.power,a.speed,a.rate0,a.rate1,a.rate2,a.rate3,a.rate4,
    Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,pow_zero,pow_one] at t
  linear_combination (t + (k-{2*i+3}*({pol(12*H)}))*p)/12

'''
src+='''theorem kernel {t b : F} (e : w = param t b) : Kernel t b := by
  have f := a.first
  have g := a.next0 f
  have h := a.next1 g
  have j := a.next2 h
  have l := a.next3 j
  refine ⟨x,a.vector,?_⟩
  rw [← e]
  funext i
  fin_cases i
  · exact f
  · exact g
  · exact h
  · exact j
  exact l

end Normal

end

end QS.RankTransverse.V.Fast.Conic
'''
dest.write_text(src)
