module

public import QS.Lib.IndependentClockExclusionSpecialize

/-! First residue on representatives in the Taylor field.
The value outside the valuation ring is arbitrary and never used. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField

noncomputable section

variable {u : Site} {x y : Ser}

def Good (u : Site) (x : Ser) := x ∈ u.E ∧ OrdGe u.o x 0

theorem Good.add (hx : u.Good x) (hy : u.Good y) : u.Good (x+y) :=
  ⟨add_mem hx.1 hy.1,u.ho.ge_add hx.2 hy.2⟩
theorem Good.sub (hx : u.Good x) (hy : u.Good y) : u.Good (x-y) :=
  ⟨sub_mem hx.1 hy.1,u.ho.ge_sub hx.2 hy.2⟩
theorem Good.mul (hx : u.Good x) (hy : u.Good y) : u.Good (x*y) :=
  ⟨mul_mem hx.1 hy.1,(u.ho.ge_mul hx.2 hy.2).mono (by simp)⟩
theorem unitAt.good (h : u.unitAt x) : u.Good x := ⟨h.1,.of_eq h.2.2⟩

def ρ (u : Site) (x : Ser) : u.Res := by
  classical
  exact if h : u.Good x then u.red (u.lift x h.1 h.2) else 0

theorem Good.value (h : u.Good x) : u.ρ x = u.red (u.lift x h.1 h.2) := by
  classical
  rw [ρ,dite_eq_left h]

theorem Good.zero (h : u.Good x) : u.ρ x = 0 ↔ Higher u.o x 0 := by
  rw [h.value,u.red_zero,u.lift_val]

theorem Good.ne (h : u.Good x) : u.ρ x ≠ 0 ↔ u.unitAt x := by
  rw [Ne,h.zero,Higher,not_or]
  exact ⟨fun ⟨hn,ho⟩ => ⟨h.1,hn,le_antisymm (le_of_not_gt ho) (h.2.resolve_left hn)⟩,
    fun hu => ⟨hu.2.1,hu.2.2.not_gt⟩⟩

theorem unitAt.res_ne (h : u.unitAt x) : u.ρ x ≠ 0 := h.good.ne.mpr h

theorem Good.sum (h : u.Good x) (k : u.Good y) : u.ρ (x+y) = u.ρ x+u.ρ y := by
  rw [(h.add k).value,h.value,k.value,← map_add]
  exact congrArg u.red (u.germ_inj rfl)

theorem Good.minus (h : u.Good x) (k : u.Good y) : u.ρ (x-y) = u.ρ x-u.ρ y := by
  rw [(h.sub k).value,h.value,k.value,← map_sub]
  exact congrArg u.red (u.germ_inj rfl)

theorem Good.prod (h : u.Good x) (k : u.Good y) : u.ρ (x*y) = u.ρ x*u.ρ y := by
  rw [(h.mul k).value,h.value,k.value,← map_mul]
  exact congrArg u.red (u.germ_inj rfl)

theorem unitAt.quot (h : u.Good y) (k : u.unitAt x) : u.ρ (y/x) = u.ρ y/u.ρ x := by
  have hv : u.Good (y/x) := ⟨div_mem h.1 k.1,
    (u.ho.ge_div h.2 k.2.1).mono (by rw [k.2.2,sub_zero])⟩
  rw [eq_div_iff k.res_ne,← hv.prod k.good,div_mul_cancel₀ _ k.2.1]

variable (u)

theorem good_base (hx : x ∈ u.F) : u.Good x := ⟨u.coeff_mem hx,u.bounded hx⟩

theorem ρ_c (z : ℂ) : u.ρ (c z) = u.constant z := by
  have h : u.Good (c z) := u.good_base (C_mem _ _)
  rw [h.value]
  rfl

theorem ρ_one : u.ρ 1 = 1 := by simpa using u.ρ_c 1
theorem ρ_zero : u.ρ 0 = 0 := by simpa using u.ρ_c 0

theorem ρ_inv (h : x ∈ u.F) : u.ρ x⁻¹ = (u.ρ x)⁻¹ := by
  by_cases hx : x = 0
  · rw [hx,inv_zero,u.ρ_zero,inv_zero]
  have hu : u.unitAt x := ⟨u.coeff_mem h,hx,u.unit h hx⟩
  rw [← one_div,hu.quot (u.good_base (one_mem _)),u.ρ_one,one_div]

end
end QS.ClockExclusion.Site
