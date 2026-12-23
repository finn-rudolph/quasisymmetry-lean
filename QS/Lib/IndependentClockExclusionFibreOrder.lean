module

public import QS.Lib.IndependentClockExclusionFibreSpan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The invariant tilt ratio generates x together with the clock.
The valuation at t = 0 is taken over all differential constants. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre

open ActiveClock ActiveClock.LogOrder MomentField IntermediateField

noncomputable section

variable {u : Site} (f : Fibre u)

def ratio := (f.x-1)/(f.x+1)/f.t^2

theorem sign_ne : f.x+1 ≠ 0 := f.sign

theorem frac : f.ratio*f.t^2 = (f.x-1)/(f.x+1) :=
  div_mul_cancel₀ _ (pow_ne_zero _ f.t_ne)

theorem away : 1-f.ratio*f.t^2 ≠ 0 := by
  let := u.residue_char
  rw [f.frac,ne_eq,sub_eq_zero,eq_div_iff f.sign_ne]
  intro h
  exact two_ne_zero (α := u.Res) (by linear_combination h)

theorem solve : f.x = (1+f.ratio*f.t^2)/(1-f.ratio*f.t^2) := by
  rw [eq_div_iff f.away,f.frac]
  field_simp [f.sign_ne]
  ring

theorem real_deriv [Algebra ℝ u.Res] (he : ∀ a : ℝ, algebraMap ℝ u.Res a = u.constant a) :
    IsRealDeriv (fun z => f.D z) := by
  refine ⟨fun a b => map_add _ _ _,fun a b => ?_,fun a => by rw [he,f.c_D]⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem invariant : f.D f.ratio = 0 := by
  let := (u.constant.comp Complex.ofRealHom).toAlgebra
  have h := f.real_deriv (fun _ => rfl)
  unfold ratio
  rw [h.div (pow_ne_zero _ f.t_ne),h.div f.sign_ne,h.sub,h.add,h.one,h.sq,
    f.x_D,f.t_D]
  field_simp [f.sign_ne,f.t_ne]
  ring

theorem second_order : ∃ o, ClockOrder (fun z => f.D z) f.t o := by
  let := u.residue_char
  let := (u.constant.comp Complex.ofRealHom).toAlgebra
  have h := f.real_deriv (fun _ => rfl)
  apply ClockOrder.exists_of h f.t_ne f.t_D
  let B := Extension (invariants fun z => f.D z) f.t⁻¹
  have ht : f.t ∈ B := by simpa only [inv_inv] using (inv_mem (show f.t⁻¹ ∈ B from variable_mem))
  have hi : f.ratio ∈ B := base_le ((QS.ClockExclusion.inv_mem_iff h _).mpr f.invariant)
  have hc (z : ℂ) : u.constant z ∈ B := base_le ((QS.ClockExclusion.inv_mem_iff h _).mpr (f.c_D _))
  apply f.span hc ht
  rw [f.solve]
  exact div_mem (add_mem (one_mem _) (mul_mem hi (pow_mem ht _)))
    (sub_mem (one_mem _) (mul_mem hi (pow_mem ht _)))

theorem tilt_limit {o : u.Res → ℚ} (ho : ClockOrder (fun z => f.D z) f.t o) :
    Higher o (f.x-1) 0 := by
  have hb : OrdGe o f.ratio 0 :=
    or_iff_not_imp_left.mpr fun hn => (ho.base _ f.invariant hn).ge
  have ht : OrdGe o (f.ratio*f.t^2) 2 :=
    (ho.order.ge_mul hb (ho.order.ge_pow (.of_eq ho.time) 2)).mono (by norm_num)
  have hh := ho.order.add_exact one_ne_zero ho.order.one (ho.order.ge_neg ht) (by norm_num)
  rw [← sub_eq_add_neg] at hh
  rw [f.solve,show (1+f.ratio*f.t^2)/(1-f.ratio*f.t^2)-1 =
    (f.ratio*f.t^2+f.ratio*f.t^2)/(1-f.ratio*f.t^2) by field_simp [hh.1]; ring]
  exact Higher.of_ge (ho.order.ge_div (ho.order.ge_add ht ht) hh.1) (by rw [hh.2]; norm_num)

end
end QS.ClockExclusion.Site.Fibre
