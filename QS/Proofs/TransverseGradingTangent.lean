module

public import QS.Proofs.TransverseGradingIdeal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The seven tangent identities for D/p. The chart variables are
centered and unsigned. The signed matrix of `ParticularAlgebraicity` uses -t here. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open Projective

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F] [Algebra ℂ F]
  {B : Subalgebra ℂ F} {m : Ideal B} {z : Jet F}

def x (z : Jet F) := z.X/z.p
def t (z : Jet F) := z.T/z.p
def a (z : Jet F) := a₀ z/z.p
def b (z : Jet F) := angular z/z.p
def s (z : Jet F) := second z/z.p^2
def y (z : Jet F) := z.K/z.G + 4
def c (z : Jet F) := z.p⁻¹
def rho (z : Jet F) := 1 + a z - t z*b z
def δ (z : Jet F) (v : F) := z.D v/z.p

namespace Slots

variable (q : Slots z m) (h : Correct z)
include q

omit [CharZero F] in
theorem rem {extra : Prop} {n : ℕ} {u : F} (l : Remainder z extra n u)
    (e : extra → Van m 1 (e₀ z/z.p^2)) : Van m 2 (u/z.p^n) := by
  induction l with
  | add _ _ h g => rw [add_div]; exact h.add g
  | sub _ _ h g => rw [sub_div]; exact h.sub g
  | @term v i j g le hi =>
    have r := ((q.vc.pow (n-i)).mul (q.factor g e)).mono
      (show 2 ≤ 1*(n-i)+j by simpa using hi)
    apply r.congr
    rw [inv_pow,← div_eq_inv_mul,div_div,← pow_add,Nat.add_sub_of_le le]

include h

theorem Q : Van m 2 (firstQ z/z.p^2) := by
  have r := q.rem (radial_row h) False.elim
  rw [h.Q,mul_zero,zero_sub] at r
  apply ((r.neg.scale q.pivot).frac 2).congr
  field_simp [h.spin,q.pn]

theorem E : Van m 1 (e₀ z/z.p^2) := by
  have u := ((q.Q h).mono (by decide : 1 ≤ 2)).sub
    (((q.vx.scale (ofNat_mem _ 8)).add (q.va.scale (ofNat_mem _ 4))).add q.vk)
  apply (u.frac 4).congr
  rw [firstQ]
  field_simp [q.pn]
  ring

theorem C : Van m 2 (firstC z/z.p^3) := by
  have r := q.rem (angular_row h) (fun _ => q.E h)
  rw [h.C,zero_add] at r
  apply (r.scale q.pivot).congr
  field_simp [h.spin,q.pn]

theorem rate_eq : rho z = z.D z.p / z.p^2 := by
  rw [rho,a,a₀,b,t,(component_rates h.toFlow h.spin).1]
  field_simp [q.pn]
  ring

omit h [CharZero F] in
theorem rate_low : Van m 1 (rho z-1) := by
  rw [rho,show 1+a z-t z*b z-1 = a z-t z*b z by ring]
  exact q.va.sub (q.vt.times q.vb.mem)

theorem dx : Van m 2 (δ z (x z)+x z) := by
  have r := q.vr.times q.vc.mem
  apply ((((q.vx.mul q.vx).add ((r.times q.vt.mem).scale (ofNat_mem _ 2))).sub
    (r.times r.mem)).sub (q.rate_low.mul q.vx)).congr
  rw [δ,x,h.der.div q.pn,h.dX,q.rate_eq h]
  field_simp [q.pn]
  ring

theorem dt : Van m 2 (δ z (t z)-b z) := by
  apply ((q.vt.mul q.vt).times q.vb.mem).congr
  rw [δ,t,b,h.der.div q.pn,(component_rates h.toFlow h.spin).2,(component_rates h.toFlow h.spin).1]
  field_simp [q.pn]
  ring

theorem da : Van m 2 (4*δ z (a z)+(8*x z+12*a z+y z)) := by
  have ht := q.vt.mul q.vt
  have k : Van m 2 (y z-k₀ z/z.p^2) := by
    have r : z.K/z.G ∈ B := by
      have l := mul_mem (sub_mem q.vk.mem (ofNat_mem _ 4)) q.pivot
      rwa [show (k₀ z/z.p^2 - 4)*(z.p^2/z.G) = z.K/z.G by
        rw [k₀]; field_simp [q.pn,h.spin]; ring] at l
    apply (ht.scale r).neg.congr
    rw [y,k₀]
    field_simp [q.pn,h.spin]
    rw [Jet.G]
    ring
  apply (((q.Q h).add k).add ((((q.vt.mul q.vb).sub (q.rate_low.mul q.va))).scale
    (ofNat_mem _ 4))).congr
  rw [δ,a,x,h.der.div q.pn,a₀,h.der.sub,q.rate_eq h,firstQ,e₀,a₀,
    (component_rates h.toFlow h.spin).1]
  field_simp [q.pn]
  ring

theorem db : Van m 2 (δ z (b z)-(s z-b z)) := by
  apply (q.rate_low.mul q.vb).neg.congr
  rw [δ,b,s,second,h.der.div q.pn,q.rate_eq h]
  field_simp [q.pn]
  ring

theorem ds : Van m 2 (δ z (s z)+(12*t z+12*b z+7*s z)) := by
  apply ((q.C h).sub ((q.rate_low.mul q.vs).scale (ofNat_mem _ 2))).congr
  rw [δ,s,b,t,h.der.div (pow_ne_zero _ q.pn),h.der.sq,q.rate_eq h,firstC]
  field_simp [q.pn]
  ring

theorem dy (hy : Van m 1 (y z)) : Van m 2 (δ z (y z)-(8*x z+8*a z)) := by
  apply (((q.vx.add q.va).mul hy).scale (ofNat_mem _ 2)).neg.congr
  rw [δ,y,x,a,a₀,h.der.add,h.der.ofNat,h.der.div h.spin,h.dK,normRate h.spin]
  field_simp [q.pn,h.spin]
  ring

theorem dc : Van m 2 (δ z (c z)+c z) := by
  apply (q.rate_low.mul q.vc).neg.congr
  rw [δ,c,h.der.inv q.pn,q.rate_eq h]
  simp only [div_eq_mul_inv,inv_pow]
  ring

end Slots

end
end QS.RankTransverse.V.Fast.Grading
