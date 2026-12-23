module

public import QS.Proofs.TransverseAlgResultant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The residue tests for simultaneous poles with bounded p/X. Use y=p/X, r=H/K and the
specialization of D/X. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Equal

variable {E : F → F} {r y d : F}

theorem ordinary (h : IsRealDeriv E) (nr : E r ≠ 0) (ny : y ≠ 0)
    (hd : E d = 0) (hy : E (r*y) = 0)
    (c : 28*r + 16*r*y^2 - 128*r*y^3 + d+4*d*y-3-11*y-28*y^2+48*y^3 = 0) :
    False := by
  have ey : E y ≠ 0 := by
    intro e
    rw [h.mul,e,mul_zero,add_zero] at hy
    exact mul_ne_zero nr ny hy
  refine ey (Joint.quartic h (a := 8/3*(-128*(r*y)-28)) (b := 8/3*(16*(r*y)-11+4*d))
    (c := 8/3*(d-3)) (d := 8/3*(28*(r*y))) ?_ ?_ ?_ ?_ ?_)
  · rw [h.mul,h.sub,h.mul,hy,h.neg,h.ofNat,h.ofNat,h.div_ofNat,h.ofNat]; ring
  · rw [h.mul,h.add,h.sub,h.mul,hy,h.mul,hd,h.ofNat,h.ofNat,h.ofNat,h.div_ofNat,h.ofNat]; ring
  · rw [h.mul,h.sub,hd,h.ofNat,h.div_ofNat,h.ofNat]; ring
  · rw [h.mul,h.mul,hy,h.ofNat,h.div_ofNat,h.ofNat]; ring
  · linear_combination 8/3*y*c

section

variable {L : Type*} [CommRing L]

def a (r : L) := 64*r^2+60*r-9
def b (r : L) := 516-1664*r
def k (r : L) := 2*r*(4*r-1)
def l (r : L) := 2-4*r
def m (r : L) := 8*r+10
def c₂ (r : L) := (128*r+60)*k r
def b₂ (r : L) := -c₂ r-1664*k r+b r*l r+2*m r*a r
def a₂ (r : L) := 1664*k r+b r*m r-5280*l r
def elim (r : L) :=
  (-2640*c₂ r-a r*a₂ r)^2-(-2640*b₂ r-b r*a₂ r)*(b r*c₂ r-a r*b₂ r)

end

theorem no_elim (h : IsRealDeriv E) (nr : E r ≠ 0) : elim r ≠ 0 := by
  have ht : Transcendental (constants h) r :=
    h.transcendental_of_deriv_ne_zero (fun _ hc => hc) nr
  intro e
  apply ht
  refine ⟨elim X,?_,?_⟩
  · intro q
    have z := congrArg (eval 0) q
    simp only [elim,a₂,b₂,c₂,a,b,k,l,m,eval_sub,eval_neg,eval_add,eval_mul,eval_pow,
      eval_X,eval_zero,eval_ofNat,eval_one] at z
    norm_num at z
  · simp only [elim,a₂,b₂,c₂,a,b,k,l,m,map_sub,map_add,map_neg,map_mul,map_pow,
      aeval_X,map_one,map_ofNat]
    exact e

theorem exceptional (h : IsRealDeriv E) (nr : E r ≠ 0)
    (hr : E r = 2*r*(1-y))
    (hy : (4*r-1)*E y = y*(2-4*r-(8*r+10)*y))
    (c : 64*r^2 + 60*r - 9 - 1664*r*y + 516*y - 2640*y^2 = 0) : False := by
  have p : -2640*y^2 + b r*y + a r = 0 := by
    unfold a b
    linear_combination c
  have q : a₂ r*y^2 + b₂ r*y + c₂ r = 0 := by
    have u := congrArg E c
    simp only [h.add,h.sub,h.mul,h.sq,h.ofNat,h.zero,hr] at u
    simp only [a₂,b₂,c₂,a,b,k,l,m]
    linear_combination (4*r-1)*u - (516-1664*r-5280*y)*hy + 2*(8*r+10)*y*c
  exact no_elim h nr (Joint.res p q)

end Equal

end

end QS.RankTransverse.V
