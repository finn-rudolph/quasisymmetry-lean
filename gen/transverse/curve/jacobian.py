from output import OUT
import sympy as sp
import math

w=sp.Symbol('w')
D=(w-4)**2+12*(w-4)+18
t=((w-4)**2-18)/D
beta=-4*(w-4)*(w-1)/D
assert sp.cancel((beta+2*t)**2-2*(1+t**2))==0
assert sp.cancel(3*beta/(t-1)+4-w)==0
assert t.subs(w,0)==sp.Rational(1,7) and beta.subs(w,0)==sp.Rational(8,7)
# First normal equation and linearization in x,a,b,s,z at the conic.
# These small inputs are the angular derivatives at the conic. Propagate by the
# normal equation directly instead of expanding higher angular derivatives.
initial=sp.sympify('[-14*v*b + 8*b**2, -48*v*b + 32*b**2 + 32, -24*v*b**2 - 64*v - 8*b**3 + 8*b, -64*v - 20*b, 116*v*b**2 - 424*v + 36*b**3 - 222*b]')
M=sp.Matrix(sp.sympify('[[v*b, 0, 0, 0, 2*v], [1/2, v*b + 2, 0, 0, 3/2*v + 1/2*b], [0, -b, 2*v*b, 1, 0], [1/2*b, 2*b, 0, 2*v*b - 2, 11/2*v*b + 1/2*b**2 + 8], [0, 0, 0, 0, v*b - 2]]'))
v,b=sp.symbols('v b')
M[2,2]+=(b+v)*(b+2*v)
M[3,2]-=2*(b+v)*(b+2*v)
def at(f): return f.subs({v:t,b:beta})
V=M.applyfunc(lambda f:sp.cancel(at(f)*D**2/2))
speed=sp.cancel(3*beta*((beta*t-2)*(t-1)-beta*(1+t*t))/(t-1)**2 * D**2/2)
H=sp.cancel(speed*sp.diff(D,w)/D)
row=sp.Matrix([initial]).applyfunc(lambda f:sp.cancel(at(f)*D**3/8))
rows=[]
for i in range(5):
    rows.append([sp.Poly(p,w,domain=sp.ZZ) for p in row])
    row=(speed*row.diff(w)+row*V-(2*i+3)*H*row).applyfunc(sp.expand)
A=sp.Matrix([[p.nth(0) for p in row] for row in rows])
inv=A.inv()
den=math.lcm(*(int(x.q) for x in inv))
B=den*inv
assert B*A==den*sp.eye(5)
def matrix(a):
    return '!!['+';\n       '.join(', '.join(map(str,row)) for row in a)+']'
def tail(p):
    terms=[]
    for (n,),k in p.terms():
        if n<1 or k==0:continue
        m='('+str(k)+')' if k<0 else str(k)
        if n>1:m+='*W^('+str(n-1)+':ℕ)'
        terms.append(m)
    return '('+(' + '.join(terms) or '0')+' : R)'
path=OUT/'TransverseAlgJacobian.lean'
src='''module

public import QS.Proofs.TransverseAlgDimension
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Five normal columns at the conic.
Parameter w=3b/(t−1)+4 sends the rational test point to zero. Clear
the denominator in each row, and test the constant coefficient alone.
-/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Conic

open Matrix Polynomial

noncomputable section

abbrev Mat (R : Type) := Matrix (Fin 5) (Fin 5) R

def testPoint (R : Type) [CommRing R] : Mat R :=
    '''+matrix(A.tolist())+'''

def certificate : Mat ℝ :=
    '''+matrix(B.tolist())+'''

set_option maxHeartbeats 2000000 in -- verify all 25 entries of the product
theorem test : (testPoint ℝ).det ≠ 0 := by
  have e : certificate * testPoint ℝ = ('''+str(den)+''' : ℝ) • (1 : Mat ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_succ,certificate,testPoint,Matrix.one_apply]
  intro h
  have t := congrArg Matrix.det e
  rw [det_mul,h,mul_zero,det_smul,det_one] at t
  norm_num at t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in -- elaborate the polynomial remainders
def rest {R : Type} [CommRing R] (W : R) : Mat R :=
    '''+matrix([[tail(p) for p in row] for row in rows])+'''

def jacobian {R : Type} [CommRing R] (w : R) : Mat R := testPoint R + w • rest w

set_option maxHeartbeats 2000000 in -- specialize each integer polynomial
theorem specialize {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : R) :
    f.mapMatrix (jacobian w) = jacobian (f w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobian,testPoint,rest,RingHom.mapMatrix_apply,map_ofNat]

theorem nonsingular : (jacobian (X : ℝ[X])).det ≠ 0 := by
  intro h
  have t := congrArg (constantCoeff : ℝ[X] →+* ℝ) h
  rw [RingHom.map_det,specialize,show constantCoeff (X : ℝ[X]) = 0 from coeff_X_zero,map_zero] at t
  exact test (by simpa only [jacobian,zero_smul,add_zero] using t)

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F] {t b : F}

def param (t b : F) := 3*b/(t-1)+4

theorem variable_param (ht : Transcendental ℝ t)
    (e : (b+2*t)^2=2*(1+t^2)) : Transcendental ℝ (param t b) := by
  let w := param t b - 4
  have n : t ≠ 1 := fun h => ht (h.symm ▸ isAlgebraic_one)
  have p : w*(t-1)=3*b := by
    unfold w param
    rw [add_sub_cancel_right,div_mul_cancel₀ _ (sub_ne_zero.mpr n)]
  have g : (w^2+12*w+18)*t = w^2-18 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr n)
    linear_combination (w*(t-1)+3*b+12*t)*p + 9*e
  have m : w^2+12*w+18 ≠ 0 := by
    intro h
    rw [h,zero_mul] at g
    have a : w = -3 := by linear_combination (g+h)/12
    rw [a] at h
    norm_num at h
  intro y
  apply ht
  have u : param t b ∈ algebraicClosure ℝ F := mem_algebraicClosure_iff.mpr y
  have v : w ∈ algebraicClosure ℝ F := sub_mem u (ofNat_mem _ 4)
  rw [show t = (w^2-18)/(w^2+12*w+18) by rw [eq_div_iff m,mul_comm,g]]
  apply mem_algebraicClosure_iff.mp
  exact div_mem (sub_mem (pow_mem v 2) (ofNat_mem _ 18))
    (add_mem (add_mem (pow_mem v 2) (mul_mem (ofNat_mem _ 12) v)) (ofNat_mem _ 18))

/-- The remaining hypothesis is the existence of a nonzero
normal vector after evaluating the five linearized rows. -/
def Kernel (t b : F) : Prop :=
  ∃ x : Fin 5 → F, x ≠ 0 ∧ jacobian (param t b) *ᵥ x = 0

theorem exclude (ht : Transcendental ℝ t) (e : (b+2*t)^2=2*(1+t^2))
    (k : Kernel t b) : False := by
  obtain ⟨x,n,h⟩ := k
  have d : (jacobian (param t b)).det ≠ 0 := by
    have a : (aeval (param t b) : ℝ[X] →ₐ[ℝ] F).toRingHom X = param t b := aeval_X _
    rw [← show (aeval (param t b) : ℝ[X] →ₐ[ℝ] F).toRingHom.mapMatrix (jacobian X) =
      jacobian (param t b) by rw [specialize,a],← RingHom.map_det]
    intro a
    exact nonsingular ((transcendental_iff_injective.mp (variable_param ht e))
      (a.trans (map_zero _).symm))
  exact n (Matrix.eq_zero_of_mulVec_eq_zero d h)

end

end QS.RankTransverse.V.Fast.Conic
'''
path.write_text(src)
