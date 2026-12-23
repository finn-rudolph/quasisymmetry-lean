module

public import QS.Lib.IndependentClockExclusionDevelop
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Expand in z at the bounded-tilt pole. The coefficient field is
the residue field of the place, with no assertion that it is ℂ. -/

@[expose] public section

namespace QS.ClockExclusion.Rapid

open ActiveClock MomentField TaylorField Site PowerSeries

noncomputable section

variable {u : Site} (w : Rapid u)

def Z : u.Reg := ⟨w.z,w.mem,fun n => (w.toParameter.smooth_z (w.smooth n).2.1).prev⟩
def X₀ : u.Reg := ⟨w.X,w.Xm,fun n => (w.smooth n).1⟩
def V₀ : u.Reg := ⟨w.V,w.Vm,fun n => (w.smooth n).2.1⟩
def U₀ : u.Reg := ⟨w.U,w.Um,fun n => (w.smooth n).2.2⟩

theorem vn : w.V ≠ 0 := mul_ne_zero w.ordinary.ne w.nz
theorem vo : u.o w.V = 0 := by
  rw [V,u.ho.mul _ _ w.ordinary.ne w.nz,w.ordinary.order,w.order]
  norm_num

def B : u.Reg := ⟨w.V⁻¹,u.inv_reg w.V₀.property w.vn w.vo⟩
theorem VB : w.V₀*w.B = 1 := Subtype.ext (mul_inv_cancel₀ w.vn)

def dev : Development u.Reg u.Res where
  res := u.res
  d := fun f => -w.B*u.Δ f
  add := by intro x y; rw [Δ_add,mul_add]
  mul := by intro x y; rw [Δ_mul]; ring
  one := by
    have hh : u.Δ 1 = 0 := Subtype.ext TaylorField.derivative_one
    rw [hh,mul_zero]

def series : u.Reg →+* u.Res⟦X⟧ := @Development.hom _ _ _ _ w.dev u.residue_char

theorem deriv (x : u.Reg) : PowerSeries.derivative (w.series x) = w.series (w.dev.d x) := by
  let := u.residue_char
  exact w.dev.deriv x

theorem delta (x : u.Reg) : w.series (u.Δ x) = -w.series w.V₀*PowerSeries.derivative (w.series x) := by
  rw [w.deriv,← map_neg,← map_mul]
  congr 1
  change u.Δ x = -w.V₀*(-w.B*u.Δ x)
  rw [← mul_assoc,show -w.V₀ * -w.B = w.V₀*w.B by ring,w.VB,one_mul]

theorem const (r : ℂ) : w.series (u.scalar r) = C (u.constant r) := by
  apply w.dev.constant
  change -w.B*u.Δ (u.scalar r) = 0
  rw [Δ_scalar,mul_zero]

theorem resX : u.res w.X₀ = 0 := by
  rw [← map_zero u.res,u.res_eq]
  change Higher _ (w.X-0) _
  rw [sub_zero]
  exact w.x_small

theorem resU : u.res w.U₀ = 0 := by
  rw [← map_zero u.res,u.res_eq]
  change Higher _ (w.U-0) _
  rw [sub_zero]
  exact w.u_small

theorem resV : u.res w.V₀ = 1 := by
  rw [← map_one u.res,u.res_eq]
  exact w.initial

theorem resZ : u.res w.Z = 0 := by
  rw [← map_zero u.res,u.res_eq]
  change Higher _ (w.z-0) _
  rw [sub_zero]
  exact w.zpos

theorem z_eq : w.series w.Z = PowerSeries.X := by
  have he : w.dev.d w.Z = 1 := by
    have hd : u.Δ w.Z = -w.V₀ := Subtype.ext (by
      change diff w.z = -w.V
      rw [diff,w.dz,V]; ring)
    change -w.B*u.Δ w.Z = 1
    rw [hd,show -w.B * -w.V₀ = w.V₀*w.B by ring,w.VB]
  have hh : PowerSeries.derivative (w.series w.Z) = PowerSeries.derivative PowerSeries.X := by
    rw [w.deriv,he,map_one,derivative_X]
  let := u.residue_char
  ext (_|n)
  · rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,constantCoeff_X]
    exact (w.dev.start _).trans w.resZ
  have h := congrArg (coeff n) hh
  rw [coeff_derivative,coeff_derivative] at h
  exact mul_right_cancel₀ (Development.succ_ne _) h

end
end QS.ClockExclusion.Rapid
