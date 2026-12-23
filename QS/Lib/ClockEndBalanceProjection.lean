module

public import QS.Lib.ClockCurveExclusionEuler
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Coefficient projection at a logarithmic place

For an arbitrary scale e choose a linear functional killing terms above
its order and the image of D minus its logarithmic rate. This projects
through unknown intermediate orders. On products the quadratic term
can be read from two ordinary leading residues at half the order.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.EndPlace

open TaylorField LaurentSeries ActiveClock IntermediateField

noncomputable section

variable {u : Curve} (w : EndPlace u) (e : Ser)

def errors : Submodule ℂ Ser where
  carrier := {x | ∃ y ∈ u.E, w.small ((x - (derivative ℂ y - c (rate u (w.index e))*y))/e)}
  zero_mem' := ⟨0,zero_mem _,Or.inl (by simp)⟩
  add_mem' := by
    rintro x z ⟨y,hy,h⟩ ⟨t,ht,g⟩
    refine ⟨y+t,add_mem hy ht,?_⟩
    convert h.add g using 1
    rw [map_add]
    ring
  smul_mem' := by
    rintro a x ⟨y,hy,h⟩
    refine ⟨c a*y,mul_mem (C_mem _ _) hy,?_⟩
    convert h.mul (w.const a) using 1
    rw [← HahnSeries.C_mul_eq_smul,derivative_mul,derivative_C]
    ring

theorem not_error (he : e ≠ 0) : e ∉ w.errors e := by
  rintro ⟨y,hy,h⟩
  let d := derivative ℂ y - c (rate u (w.index e))*y
  have hd : w.small (d/e-c 1) := by
    convert h.mul (w.const (-1)) using 1
    rw [map_neg,map_one]
    unfold d
    field_simp
    ring
  obtain ⟨hn,ho⟩ := hd.unit one_ne_zero
  have hdn := (div_ne_zero_iff.mp hn).1
  have hyn : y ≠ 0 := by
    intro hy'
    apply hdn
    simp [d,hy']
  rw [w.law.div hdn he] at ho
  have hl : w.small (d/y-c (rate u (w.index y) - rate u (w.index e))) := by
    convert w.log_near hy hyn using 1
    rw [map_sub]
    unfold d
    field_simp
    ring
  by_cases hh : rate u (w.index y) - rate u (w.index e) = 0
  · have hh' := mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero u.nn) (sub_eq_zero.mp hh)
    have hi : w.index y = w.index e := by exact_mod_cast hh'
    have heq := (div_left_inj₀ w.pole.ne).mp hi
    rw [hh,map_zero,sub_zero] at hl
    have ht := hl.resolve_left (div_ne_zero hdn hyn)
    rw [w.law.div hdn hyn,heq,ho] at ht
    exact lt_irrefl _ ht
  have ht := (hl.unit hh).2
  rw [w.law.div hdn hyn] at ht
  exact hh (sub_eq_zero.mpr (by rw [index,index,← sub_eq_zero.mp ht,sub_eq_zero.mp ho]))

structure Projection where
  coeff : Ser →ₗ[ℂ] ℂ
  norm : coeff e = 1
  vanish : ∀ {x}, x ∈ w.errors e → coeff x = 0

theorem projection (he : e ≠ 0) : Nonempty (w.Projection e) := by
  obtain ⟨f,hf,hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (w.not_error e he) inferInstance
  refine ⟨⟨(f e)⁻¹ • f,?_,?_⟩⟩
  · simpa only [LinearMap.smul_apply,smul_eq_mul] using inv_mul_cancel₀ hf
  · intro x hx
    have hz : f x ∈ (w.errors e).map f := ⟨x,hx,rfl⟩
    rw [hm,Submodule.mem_bot] at hz
    rw [LinearMap.smul_apply,hz,smul_zero]

namespace Projection

variable {w e} (l : w.Projection e)

theorem mul_c (a : ℂ) (x : Ser) : l.coeff (c a*x) = a*l.coeff x := by
  rw [HahnSeries.C_mul_eq_smul,map_smul,smul_eq_mul]

theorem high {x : Ser} (h : w.small (x/e)) : l.coeff x = 0 :=
  l.vanish ⟨0,zero_mem _,by simpa using h⟩

theorem residue {x : Ser} {a : ℂ} (he : e ≠ 0) (h : w.small (x/e-c a)) : l.coeff x = a := by
  have hh : w.small ((x-c a*e)/e) := by rwa [sub_div,mul_div_cancel_right₀ _ he]
  have hl := l.high hh
  rw [map_sub,l.mul_c,l.norm,mul_one] at hl
  exact sub_eq_zero.mp hl

theorem D {x : Ser} (h : x ∈ u.E) :
    l.coeff (derivative ℂ x) = rate u (w.index e)*l.coeff x := by
  have he := l.vanish (x := derivative ℂ x - c (rate u (w.index e))*x)
    ⟨x,h,Or.inl (by rw [sub_self,zero_div])⟩
  rw [map_sub,l.mul_c] at he
  exact sub_eq_zero.mp he

end Projection

end

end QS.ClockCurve.Curve.EndPlace
