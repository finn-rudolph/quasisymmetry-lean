module

public import QS.Proofs.TransverseAlgNormal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! First variation of the angular conic with t fixed in the choice of normal coordinates. Use the
rational parameter only after taking the residue. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Conic

open Matrix

variable {t b k : F} {D : F → F} {x : Fin 5 → F}

/-- Write z=1/(pK). The five components of x are the scaled first
variations of X/p, α/p, β/p+I/p, Dβ/p²−2I/p and z, in the chart
with t=T/p unchanged. Subtract k times each component for the change
of scale. Multiply the second and fourth rate equations by two. -/
structure Variation (t b : F) (D : F → F) (k : F) (x : Fin 5 → F) : Prop where
  der : IsRealDeriv D
  turn : D t = b*(1+t^2)
  spin : D b = b*(b*t-2)
  rateX : D (x 0) = t*b*x 0 + 2*t*x 4 - k*x 0
  rateA : 2*D (x 1) = x 0 + 2*(t*b+2)*x 1 + (3*t+b)*x 4 - 2*k*x 1
  rateB : D (x 2) = -b*x 1 + (2*t^2+5*t*b+b^2)*x 2 + x 3 - k*x 2
  rateS : 2*D (x 3) = b*x 0 + 4*b*x 1 + 2*(-4*t^2-6*t*b-2*b^2)*x 2 +
    2*(2*t*b-2)*x 3 + (11*t*b+b^2+16)*x 4 - 2*k*x 3
  rateZ : D (x 4) = (t*b-2)*x 4 - k*x 4
  vector : x ≠ 0
  residual :
    (-14*t*b+8*b^2)*x 0 + (-48*t*b+32*b^2+32)*x 1 +
    (-24*t*b^2-64*t-8*b^3+8*b)*x 2 + (-64*t-20*b)*x 3 +
    (116*t*b^2-424*t+36*b^3-222*b)*x 4 = 0

def den (w : F) := w^2+4*w-14

theorem coordinates (ht : Transcendental ℝ t) (e : (b+2*t)^2 = 2*(1+t^2))
    {w : F} (eq : w = param t b) :
    den w ≠ 0 ∧ t = ((w-4)^2-18)/den w ∧ b = -4*(w-4)*(w-1)/den w := by
  have n : t ≠ 1 := fun h => ht (h.symm ▸ isAlgebraic_one)
  have p : (w-4)*(t-1)=3*b := by
    rw [eq,param,add_sub_cancel_right,div_mul_cancel₀ _ (sub_ne_zero.mpr n)]
  have g : den w*t = (w-4)^2-18 := by
    unfold den
    apply mul_left_cancel₀ (sub_ne_zero.mpr n)
    linear_combination ((w-4)*(t-1)+3*b+12*t)*p + 9*e
  have m : den w ≠ 0 := by
    intro h
    rw [h,zero_mul] at g
    unfold den at h
    have a : w = 1 := by linear_combination (g+h)/12
    rw [a] at h
    norm_num at h
  refine ⟨m,by rw [eq_div_iff m,mul_comm,g],?_⟩
  rw [eq_div_iff m]
  unfold den at g ⊢
  linear_combination (w-4)*g/3 - (w^2+4*w-14)*p/3

namespace Variation

variable (a : Variation t b D k x)
include a

theorem speed (n : t ≠ 1) {w : F} (eq : w = param t b) :
    D w = (w-4)*(b*t-2-(w-4)*(1+t^2)/3) := by
  have m := sub_ne_zero.mpr n
  rw [eq,param,a.der.add,a.der.ofNat,a.der.div m,a.der.mul,a.der.ofNat,
    a.der.sub,a.der.one,a.spin,a.turn]
  field_simp
  ring

set_option maxHeartbeats 1500000 in -- rescale the six polynomial rate equations
theorem normal (ht : Transcendental ℝ t) (e : (b+2*t)^2=2*(1+t^2))
    {w : F} (eq : w = param t b) :
    Normal w (fun f => 6*(den w)^2 * D f) (6*(den w)^2*k) x := by
  have n : t ≠ 1 := fun h => ht (h.symm ▸ isAlgebraic_one)
  obtain ⟨m,f,g⟩ := coordinates ht e eq
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,a.vector,?_⟩
  · intro u v
    rw [a.der.add,mul_add]
  · intro u v
    rw [a.der.mul]
    ring
  · intro r
    rw [a.der.const,mul_zero]
  · rw [a.speed n eq,f,g]
    field_simp
    unfold den
    ring
  · rw [a.rateX,f,g]
    field_simp
    unfold den
    ring
  · rw [show D (x 1) = (x 0 + 2*(t*b+2)*x 1 + (3*t+b)*x 4 - 2*k*x 1)/2
        from by linear_combination a.rateA/2,f,g]
    field_simp
    unfold den
    ring
  · rw [a.rateB,f,g]
    field_simp
    unfold den
    ring
  · rw [show D (x 3) = (b*x 0 + 4*b*x 1 + 2*(-4*t^2-6*t*b-2*b^2)*x 2 +
        2*(2*t*b-2)*x 3 + (11*t*b+b^2+16)*x 4 - 2*k*x 3)/2
        from by linear_combination a.rateS/2,f,g]
    field_simp
    unfold den
    ring
  · rw [a.rateZ,f,g]
    field_simp
    unfold den
    ring
  have h := a.residual
  rw [f,g] at h
  field_simp at h
  unfold den at h
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,jacobian,testPoint,rest]
  linear_combination h/8

theorem impossible (ht : Transcendental ℝ t) (e : (b+2*t)^2=2*(1+t^2)) : False :=
  exclude ht e ((a.normal ht e rfl).kernel rfl)

end Variation

end Fast.Conic

end

end QS.RankTransverse.V
