module

public import QS.Lib.HorizonVelocityPivots
import Mathlib.Tactic.Ring

/-! Tangency to the moving H1 curve. Clear u to express the
derivatives of A, B and S by polynomial identities, keeping both
isotropic signs at once. The three correction terms are D c + 1
and the two errors in the polar pivots. -/

public section

namespace QS.IndependentClock.Horizon.Velocity.Chart

open Slice

variable {K : Type*} [Field K] {D : Derivation ℤ K K} {x : ℕ → K}
  {R : Subring K} (h : Chart D x R)

include h

theorem dG : Vanish R x (c x*D (G x)) := by
  have he : (c x • D) (G x) = 2*(D (c x)+a x)*G x := by
    simp only [G,sq,map_add,Derivation.leibniz,smul_eq_mul]
    simp only [smul_apply,smul_eq_mul,h.du,h.dv]
    ring
  change Vanish R x ((c x • D) (G x))
  rw [he]
  exact h.G₀.left (R.mul_mem (ofNat_mem R 2) (R.add_mem h.dc_mem h.alpha))

variable [CharZero K] (hu : u x ≠ 0)
include hu

private theorem clear {z : K} (hz : Vanish R x (u x*(2*z))) : Vanish R x z :=
  (hz.cancel hu (h.coords _ (by simp [compactCoords]))).cancel (by norm_num) (h.inv_nat 2)

theorem dA : Vanish R x (c x*D (A x)) := by
  let U := u x
  let V := v x
  let P := a x
  apply h.clear hu
  have he : U*(2*((c x • D) (A x))) =
      2*(P+2*U)*(4*P+1)*G x - 2*V*(4*P+1)*B x - U*(4*P+1)*A x +
      2*U*(A x+4*U*P)*(D (c x)+1) + U*(1+4*U)*(2*l x-radial U P) := by
    have hn (n : ℕ) [n.AtLeastTwo] : (c x • D) (OfNat.ofNat n) = 0 := (c x • D).map_natCast n
    simp only [U,V,P,A,B,G,radial,map_add,Derivation.map_one_eq_zero,Derivation.leibniz,
      smul_eq_mul,hn]
    simp only [smul_apply,smul_eq_mul,h.du,h.da]
    ring
  change Vanish R x (U*(2*((c x • D) (A x))))
  rw [he]
  refine ((((h.G₀.left ?_).sub (h.B₀.left ?_)).sub (h.A₀.left ?_)).add
    (h.dc₀.left ?_)).add (h.radial_error.left ?_)
  all_goals
    repeat' first | exact h.U | exact h.V | exact h.alpha | exact h.A₀.mem | exact R.one_mem |
      apply R.mul_mem | apply R.add_mem | apply ofNat_mem

theorem dB : Vanish R x (c x*D (B x)) := by
  let U := u x
  let V := v x
  let P := a x
  let b := ratio x 4 41
  apply h.clear hu
  have he : U*(2*((c x • D) (B x))) =
      U*S x + (2*(P*U-b*V+2*U^2-2*U)+4*U*(D (c x)+1))*B x +
      2*P*b*G x + U*V*(2*l x-radial U P) := by
    have hn (n : ℕ) [n.AtLeastTwo] : (c x • D) (OfNat.ofNat n) = 0 := (c x • D).map_natCast n
    simp only [U,V,P,b,B,G,S,radial,map_add,Derivation.leibniz,smul_eq_mul,hn]
    simp only [smul_apply,smul_eq_mul,h.du,h.dv,h.da,h.db]
    ring
  change Vanish R x (U*(2*((c x • D) (B x))))
  rw [he]
  refine (((h.S₀.left h.U).add (h.B₀.left ?_)).add (h.G₀.left ?_)).add (h.radial_error.left ?_)
  all_goals
    repeat' first | exact h.U | exact h.V | exact h.alpha | exact h.beta | exact h.dc₀.mem |
      apply R.mul_mem | apply R.add_mem | apply R.sub_mem | apply ofNat_mem | apply pow_mem

theorem dS : Vanish R x (c x*D (S x)) := by
  let U := u x
  let V := v x
  let P := a x
  let b := ratio x 4 41
  let s := second x 4
  apply h.clear hu
  have he : U*(2*((c x • D) (S x))) =
      (6*U*(D (c x)+1)-6*P*U-2*b*V-4*U^2-11*U)*S x -
      2*(16*P*U^2+12*P*U+4*P*V^2-4*b*U*V+8*U^3+8*U^2+5*U)*B x +
      2*P*(4*P*V-4*P*b+b+8*U*V)*G x + 18*U*V*A x -
      2*U*V*(U+P)*(D (c x)+1) + U*V*(1+4*U-8*P)*(2*l x-radial U P) +
      2*U^2*(2*q x-angular U V P b s) := by
    have hn (n : ℕ) [n.AtLeastTwo] : (c x • D) (OfNat.ofNat n) = 0 := (c x • D).map_natCast n
    simp only [U,V,P,b,s,A,B,G,S,radial,angular,sq,map_add,map_sub,Derivation.leibniz,
      smul_eq_mul,hn]
    simp only [smul_apply,smul_eq_mul,h.du,h.dv,h.da,h.ds]
    ring
  change Vanish R x (U*(2*((c x • D) (S x))))
  rw [he]
  refine ((((((h.S₀.left ?_).sub (h.B₀.left ?_)).add (h.G₀.left ?_)).add
    (h.A₀.left ?_)).sub (h.dc₀.left ?_)).add (h.radial_error.left ?_)).add
      (h.angular_error.left ?_)
  all_goals
    repeat' first | exact h.U | exact h.V | exact h.alpha | exact h.beta | exact h.dc₀.mem |
      exact R.one_mem | apply R.mul_mem | apply R.add_mem | apply R.sub_mem |
      apply ofNat_mem | apply pow_mem

theorem normal_velocities : ∀ t ∈ w x :: normals x, Vanish R x (c x*D t) := by
  intro t ht
  simp only [normals,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.dW₀
  · exact h.dA hu
  · exact h.dB hu
  · exact h.dS hu
  · exact h.dG
  · exact h.dY₀
  · exact h.dC₀

end QS.IndependentClock.Horizon.Velocity.Chart
