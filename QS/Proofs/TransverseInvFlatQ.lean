module

public import QS.Proofs.TransverseInvFlat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Exclude the constant remainders in the linear case using Q and the two possible second-order
relations from N. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

theorem quadratic_coeff {K r : F} (hk : Transcendental ℝ K) (hu : K*r=1)
    (a b c : ℝ) (he : algebraMap ℝ F a*K + algebraMap ℝ F b + algebraMap ℝ F c*r = 0) :
    a = 0 ∧ c = 0 := by
  let p : ℝ[X] := C a * X^2 + C b * X + C c
  have hp : p = 0 := by
    apply (transcendental_iff_injective.mp hk)
    simp only [p,map_add,map_mul,map_pow,aeval_C,aeval_X,map_zero]
    linear_combination K*he - algebraMap ℝ F c*hu
  constructor
  · have q := congrArg (fun u : ℝ[X] => u.coeff 2) hp
    simpa [p,coeff_C_mul,coeff_X_pow] using q
  · have q := congrArg (fun u : ℝ[X] => u.coeff 0) hp
    simpa [p] using q

variable [CharZero LField] {z : Jet LField} {y t : ℝ}

theorem Flat.jets (p : Flat z y t) (h : Moving z) :
    z.D z.p = 2*(z.X^2+2*z.r*algebraMap ℝ LField t+3*z.r^2) ∧
    z.D z.T = -4*z.r*z.X ∧
    z.D (z.D z.p) = 4*z.X^3-12*z.r^2*z.X ∧
    z.D (z.D z.T) = 4*z.r*z.X^2-8*z.r^2*algebraMap ℝ LField t-12*z.r^3 := by
  obtain ⟨hp,ht⟩ := p.values h
  have h1 : z.D z.p = 2*(z.X^2+2*z.r*algebraMap ℝ LField t+3*z.r^2) := by
    rw [hp,h.der.mul,h.der.ofNat,h.dX,ht]
    ring
  have h2 : z.D z.T = -4*z.r*z.X := by
    rw [ht,h.der.add,h.der.const,h.der.mul,h.der.ofNat,h.dr,hp]
    ring
  refine ⟨h1,h2,?_,?_⟩
  · rw [h1]
    simp only [h.der.mul,h.der.add,h.der.const,h.der.ofNat,h.der.sq,h.dX,h.dr,hp,ht]
    ring
  · rw [h2]
    simp only [h.der.mul,h.der.neg,h.der.ofNat,h.dX,h.dr,hp,ht]
    ring

set_option maxHeartbeats 1000000 in -- substitute the integrated law and both pairs of jets
theorem Flat.q (p : Flat z y t) (h : Moving z) :
    3*z.Q = algebraMap ℝ LField (8*y*(z.c.I^2-t^2))*z.K +
      algebraMap ℝ LField ((-28-296*y)*t+(4-32*y)*z.c.I-2*z.c.P) +
      algebraMap ℝ LField (-4*t*(t+z.c.I)^2-480*y-52)*z.r := by
  obtain ⟨hp,ht⟩ := p.values h
  obtain ⟨p1,t1,p2,t2⟩ := p.jets h
  have hx := p.integrate h
  unfold Jet.Q
  rw [p2,t2,p1,t1,hp,ht,p.tilt,p.cross]
  simp only [map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat,map_zero]
  let I := algebraMap ℝ LField z.c.I
  let T := algebraMap ℝ LField t
  let Y := algebraMap ℝ LField y
  linear_combination (80*z.r^2 - 32*z.r*I + 24*z.r*T - 80*z.X^2 +
    8*I^2 - 8*T^2)*hx + (80*z.r*Y + 12*z.r - 32*I*Y + 24*T*Y + 8*T)*h.unit

theorem Flat.absurd (p : Flat z y t) (h : Moving z) (hq : z.Q = 0) : False := by
  have eq := (p.q h).symm
  rw [hq,mul_zero] at eq
  obtain ⟨ha,hc⟩ := quadratic_coeff (transc h.der h.changeK) h.unit _ _ _ eq
  have hy : y ≠ 0 := by rcases p.lift with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  have hb := (mul_eq_zero.mp ha).resolve_left (mul_ne_zero (by norm_num) hy)
  have hs : (z.c.I+t)*(z.c.I-t) = 0 := by linear_combination hb
  have hz : z.c.I+t = 0 := by
    rcases mul_eq_zero.mp hs with e|e
    · exact e
    rcases p.lift with ⟨_,u⟩|⟨_,u⟩ <;>
      rcases mul_eq_zero.mp u with hu|hu <;> linarith
  rw [add_comm t,hz] at hc
  rcases p.lift with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num at hc

end

end QS.RankTransverse.V
