module

public import QS.Lib.ParticularAlgTrace
public import QS.Lib.ParticularAlgM
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.EndPoint

noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R] (D : Derivation ℂ R R)

open Cert RowLift Symbols Form Rows

theorem natUnit (R : Type) [CommRing R] [Algebra ℂ R] (n : ℕ) [n.AtLeastTwo] :
    IsUnit (OfNat.ofNat n : R) := by
  have h : IsUnit (OfNat.ofNat n : ℂ) := isUnit_iff_ne_zero.mpr (NeZero.ne _)
  simpa only [map_ofNat] using h.map (algebraMap ℂ R)

def U (p T : R) := p*D p + T*D T
def J (p T : R) := p*D T - T*D p
def S (p T : R) := D p^2 + D T^2

variable {P T Y K N : R} {c : ℕ → ℂ}

theorem C_dynamics (h : eval (trace D c K Y N P T) (Weight.top weight 3 angularRow) = 0) :
    2*D (D (J D P T)) + 11*D (J D P T) + 14*J D P T = 0 := by
  rw [checked _ angular_check] at h
  simp only [angularTop, scale, Form.sq, value, trace, third, second, one_mul, mul_one,
    map_add] at h
  apply (natUnit R 12).mul_left_cancel
  simp only [J, map_sub, D.leibniz, smul_eq_mul, map_add]
  linear_combination -h

theorem M_dynamics (hy : IsUnit Y)
    (hu : D (U D P T) = -2*U D P T)
    (h : eval (trace D c K Y N P T) (Weight.top weight 4 Mrow) = 0) :
    2*D (D (S D P T)) + 13*D (S D P T) + 21*S D P T = 0 := by
  rw [checked _ M_check] at h
  simp only [Mtop, topPart, scale, Form.sq, value, trace, third, second, one_mul, mul_one,
    map_add, Nat.reduceAdd] at h
  have ht := (hy.mul hy).mul_left_cancel (h.trans (mul_zero _).symm)
  apply (natUnit R 12).mul_left_cancel
  simp only [U, S, pow_two, map_add, D.leibniz, smul_eq_mul] at hu ⊢
  linear_combination ht + 180*hu

end

end QS.ParticularAlg.EndPoint
