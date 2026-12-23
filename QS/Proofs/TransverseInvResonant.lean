module

public import QS.Proofs.TransverseInvReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The resonant finite place. Compare leading rational coefficients within the original field. In
the resonance the speed p-X is strictly smaller than either p or X. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField IsLocalRing

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F] {o : F → ℚ}
variable {z : Jet F} {J u I : F} {θ σ : ℚ}

def Near (o : F → ℚ) (x : F) (a : ℚ) : Prop := Higher o (x-(a:F)) 0

namespace Near

variable {x y : F} {a b : ℚ}

theorem ge (h : Near o x a) (v : Over o) : OrdGe o x 0 := v.mem_valuationSubring.mp (v.lift_rat h)

theorem zero (h : Higher o x 0) : Near o x 0 := by simpa only [Near,Rat.cast_zero,sub_zero] using h

theorem num (v : Over o) (n : ℕ) [n.AtLeastTwo] :
    Near o (OfNat.ofNat n : F) (OfNat.ofNat n : ℚ) := by
  simp only [Near,Rat.cast_ofNat,sub_self]
  exact Higher.zero _ _

theorem add (h : Near o x a) (v : Over o) (l : Near o y b) : Near o (x+y) (a+b) := by
  rw [Near,Rat.cast_add,show x+y-((a:F)+b) = x-a+(y-b) by ring]
  exact Higher.add h v l

theorem sub (h : Near o x a) (v : Over o) (l : Near o y b) : Near o (x-y) (a-b) := by
  rw [Near,Rat.cast_sub,show x-y-((a:F)-b) = x-a+(-(y-b)) by ring]
  obtain ⟨q,e,t⟩ := l
  exact Higher.add h v ⟨q,e,v.ge_neg t⟩

theorem mul (h : Near o x a) (v : Over o) (l : Near o y b) : Near o (x*y) (a*b) := by
  rw [Near,Rat.cast_mul,show x*y-(a:F)*b = (x-a)*y+(y-b)*a by ring]
  have r := (Higher.mul h v (l.ge v)).add v (Higher.mul l v (v.rational a))
  rw [add_zero] at r
  exact r

theorem rational (h : Near o x a) (v : Over o) (hz : x = 0) : a = 0 := by
  obtain ⟨q,e,t⟩ := h
  rw [hz,zero_sub] at t
  have m : OrdGe o (algebraMap ℝ F (a:ℝ)) q := by simpa using v.ge_neg t
  exact_mod_cast v.real_zero e m

end Near

structure Resonant (z : Jet F) (o : F → ℚ) (J u : F) (θ σ : ℚ) : Prop
    extends PlaceData z o J u θ σ where
  fixed : o z.K = 0
  pos : 0 < θ
  x : z.X ≠ 0
  tilt : o z.X = -θ

namespace Resonant

variable (h : Resonant z o J u θ σ)
include h

theorem relative : Higher o (z.p-z.X) (-θ) :=
  ⟨_,lt_add_of_pos_right _ h.sigma_pos,h.speed_unit h.fixed⟩

theorem velocity : z.p ≠ 0 ∧ o z.p = -θ := by
  have q := h.over.add_exact h.x h.tilt (h.speed_unit h.fixed)
    (lt_add_of_pos_right _ h.sigma_pos)
  rw [show z.X+(z.p-z.X) = z.p by ring] at q
  exact q

theorem spin_bound : OrdGe o z.T (-(2*θ)) := by
  have v := h.over
  have x := OrdGe.of_eq h.tilt
  have d := h.lower h.X x
  rw [h.flow.dX] at d
  have s := h.pos
  apply v.speed_tilt h.flow.toRates h.fixed
  have er := v.ge_add (d.mono (by linarith : -(2*θ) ≤ -θ-θ))
    ((v.sq0 (h.reciprocal_unit h.fixed)).mono (by linarith))
  simpa only [sub_add_cancel,add_sub_cancel_left] using
    v.ge_sub er ((v.square x).mono (by linarith))

theorem dtilt : Near o (u⁻¹*(z.D z.X)/z.X) (-θ) := by
  have c := (h.first h.X (OrdGe.of_eq h.tilt)).divide h.over h.x
  rw [sub_div,mul_div_cancel_right₀ _ h.x,h.tilt,sub_self] at c
  exact c

theorem tilt_near (b : Higher o z.T (-(2*θ))) : Near o (u⁻¹*z.X) (-θ) := by
  have v := h.over
  have r := h.reciprocal_unit h.fixed
  have s := h.pos
  have d := b.mul v (v.mul0 (v.num 2) r)
  rw [add_zero] at d
  have e := d.add v (show Higher o (-(z.r^2)) (-(2*θ)) from
    ⟨0,by linarith,v.ge_neg (v.sq0 r)⟩)
  have k := (e.mul v (OrdGe.of_eq h.tilt_ord)).divide v h.x
  rw [h.tilt,show -(2*θ)+θ- -θ = 0 by ring] at k
  have m := h.dtilt.sub v (Near.zero k)
  rw [sub_zero,h.flow.dX,← sub_div,
    show u⁻¹*(z.X^2+2*z.r*z.T-z.r^2)-(z.T*(2*z.r)+ -(z.r^2))*u⁻¹ = u⁻¹*z.X*z.X by ring,
    mul_div_cancel_right₀ _ h.x] at m
  exact m

theorem p_near (b : Higher o z.T (-(2*θ))) : Near o (u⁻¹*z.p) (-θ) := by
  have e := h.relative.mul h.over (OrdGe.of_eq h.tilt_ord)
  rw [neg_add_cancel,mul_comm] at e
  simpa only [zero_add,← mul_add,sub_add_cancel] using
    (Near.zero e).add h.over (h.tilt_near b)

end Resonant

end

end QS.RankTransverse.V
