module

public import QS.Proofs.TransverseInvResonant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! In the Riccati resonance, any pole of G has order twice that of X. No assumption of
non-cancellation in the sum of squares is needed for the indicial equation. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F] {o : F → ℚ}
variable {z : Jet F} {J u : F} {θ σ : ℚ}

namespace Resonant

variable (h : Resonant z o J u θ σ)
include h

theorem lower_terms (ng : o z.G < 0) :
    Higher o (((-2*z.r^2+8*z.r*algebraMap ℝ F z.c.I)*z.G - 4*z.r*z.cross - z.remainder)*
      (u⁻¹)^2 / z.G) 0 := by
  let ε := min θ (-o z.G)
  have e : 0 < ε := lt_min h.pos (neg_pos.mpr ng)
  have ht : ε ≤ θ := min_le_left _ _
  have hg : ε ≤ -o z.G := min_le_right _ _
  have v := h.over
  have g : OrdGe o z.G (o z.G) := Or.inr le_rfl
  have r := h.reciprocal_unit h.fixed
  have l := v.ge_add (v.mul0 (v.ge_neg (v.num 2)) (v.sq0 r))
    (v.mul0 (v.mul0 (v.num 8) r) (v.ge z.c.I))
  have p := OrdGe.of_eq h.velocity.2
  have t : OrdGe o z.T (o z.G-2*θ+ε+θ) :=
    v.components (g.mono (by linarith)) p (by linarith)
  have m := h.remainder_bound h.fixed h.pos.le (by linarith : o z.G-2*θ+ε ≤ -2*θ)
    le_rfl (OrdGe.of_eq h.tilt) p t
  have d := v.ge_sub (v.ge_sub ((v.times l g).mono (by linarith : o z.G-2*θ+ε ≤ o z.G))
    ((v.times (v.mul0 (v.num 4) r) h.angular).mono (by linarith))) m
  exact ⟨_,by linarith,v.ge_div (v.ge_mul d (v.square (OrdGe.of_eq h.tilt_ord))) h.spin⟩

set_option maxHeartbeats 1200000 in -- clear the two nonzero denominators X and G
theorem balance (hq : z.Q = 0) (ng : o z.G < 0) :
    Near o (4*z.jet u⁻¹ z.G 2 + 2*(u⁻¹*z.X)*(u⁻¹*z.X) -
      ((8*(u⁻¹*z.p)+2*(u⁻¹*z.X))*z.jet u⁻¹ z.G 1 +
        (4*(u⁻¹*z.X)*((u⁻¹*z.p)-(u⁻¹*z.X))+6*(u⁻¹*z.D z.X/z.X)*(u⁻¹*z.X)))) 0 := by
  convert Near.zero (h.lower_terms ng) using 1
  simp only [Jet.jet,Function.iterate_succ_apply',Function.iterate_zero_apply]
  have x := h.x
  have g := h.spin
  generalize u⁻¹ = H
  have e := h.flow.grouped hq
  field_simp
  linear_combination H^2*e

theorem indicial (hq : z.Q = 0) (b : Higher o z.T (-(2*θ))) (ng : o z.G < 0) :
    o z.G = -(2*θ) := by
  have v := h.over
  have x := h.tilt_near b
  have p := h.p_near b
  have w : Near o (z.jet u⁻¹ z.G 1) (falling (o z.G) θ 1) := h.jet_initial h.G h.spin 1
  have a : Near o (z.jet u⁻¹ z.G 2) (falling (o z.G) θ 2) := h.jet_initial h.G h.spin 2
  have t := ((Near.num v 4).mul v a).add v (((Near.num v 2).mul v x).mul v x)
  have u1 := (((Near.num v 8).mul v p).add v ((Near.num v 2).mul v x)).mul v w
  have u2 := (((Near.num v 4).mul v x).mul v (p.sub v x)).add v
    (((Near.num v 6).mul v h.dtilt).mul v x)
  have he := ((t.sub v (u1.add v u2)).sub v (h.balance hq ng)).rational v (sub_self _)
  norm_num [falling] at he
  have eq : (2*o z.G-θ)*(o z.G+2*θ) = 0 := by linear_combination he / 2
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp eq).resolve_left (by linarith [h.pos]))

end Resonant

end

end QS.RankTransverse.V
