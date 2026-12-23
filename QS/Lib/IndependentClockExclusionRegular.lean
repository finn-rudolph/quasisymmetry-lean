module

public import QS.Lib.IndependentClockExclusionRapidSmooth
import Mathlib.Tactic.Ring

/-! The subring of the state field with all ordinary derivatives
bounded. Evaluation at the pole maps it to the residue field. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField LaurentSeries TaylorField

noncomputable section

variable (u : Site)

def reg : Subring Ser where
  carrier := {x | x ∈ u.E ∧ ∀ n, u.Smooth n x}
  one_mem' := ⟨one_mem _,fun n => u.clock_smooth (one_mem _) n⟩
  zero_mem' := ⟨zero_mem _,fun n => u.clock_smooth (zero_mem _) n⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1,fun n => (hx.2 n).add (hy.2 n)⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1,fun n => (hx.2 n).mul (hy.2 n)⟩
  neg_mem' hx := ⟨neg_mem hx.1,fun n => (hx.2 n).neg⟩

abbrev Reg := ↥u.reg

def locMap : u.Reg →+* u.Loc :=
  let f (x : u.Reg) := u.lift x x.property.1 ((x.property.2 0).bound)
  { toFun := f
    map_one' := u.germ_inj rfl
    map_zero' := u.germ_inj rfl
    map_add' := fun _ _ => u.germ_inj rfl
    map_mul' := fun _ _ => u.germ_inj rfl }

def res : u.Reg →+* u.Res := u.red.comp u.locMap

theorem res_eq (x y : u.Reg) : u.res x = u.res y ↔ Higher u.o ((x:Ser)-(y:Ser)) 0 := by
  rw [← sub_eq_zero,← map_sub]
  exact u.red_zero _

theorem clock_mem {x : Ser} (h : x ∈ u.d.pairClockField u.s) : x ∈ u.reg :=
  ⟨u.finite.choose (Torsion.le_over (u.overClock h)),u.clock_smooth h⟩

def scalar : ℂ →+* u.Reg := c.codRestrict u.reg (fun r => u.clock_mem (C_mem _ r))
def constant : ℂ →+* u.Res := u.res.comp u.scalar

theorem const_val (x : ℂ) : u.res (u.scalar x) = u.constant x := rfl

def Δ (x : u.Reg) : u.Reg :=
  ⟨diff x, u.regular _ x.property.1,fun n => (x.property.2 (n+1)).deriv⟩

theorem Δ_add (x y : u.Reg) : u.Δ (x+y) = u.Δ x+u.Δ y :=
  Subtype.ext (map_add (derivative ℂ) x.val y.val)

theorem Δ_mul (x y : u.Reg) : u.Δ (x*y) = u.Δ x*y+x*u.Δ y :=
  Subtype.ext (derivative_mul x.val y.val)

theorem Δ_scalar (r : ℂ) : u.Δ (u.scalar r) = 0 := Subtype.ext (derivative_C _)

theorem inv_reg {x : Ser} (h : x ∈ u.reg) (hn : x ≠ 0) (ho : u.o x = 0) : x⁻¹ ∈ u.reg := by
  refine ⟨inv_mem h.1,?_⟩
  intro n
  induction n with
  | zero => exact Smooth.base (.of_eq (by rw [u.ho.inv hn,ho,neg_zero]))
  | succ n ih =>
    have he := (h.2 n).product_error ih
    have hh := mul0 (h.2 (n+1) _ le_rfl) ih.bound
    rw [mul_inv_cancel₀ hn,nth_succ n (1:Ser),show diff 1 = 0 from derivative_one,nth_zero',
      zero_sub] at he
    have hb : OrdGe u.o (x*nth (n+1) x⁻¹) 0 := by
      convert u.ho.ge_sub (u.ho.ge_neg hh) he using 1
      ring
    apply ih.step
    have hl := u.ho.ge_div hb hn
    rw [mul_div_cancel_left₀ _ hn,ho,sub_zero] at hl
    exact hl

end
end QS.ClockExclusion.Site
