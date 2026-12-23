module

public import QS.Proofs.DiskRowsSolve
public import QS.Proofs.DiskRowsStrength
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The leading displacement is forced already by the constant disk pairings,
linear longitudinal equation and constant Jacobian. No ambient gradient lemma is needed. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {d : PressureData} {Y : Triple}

theorem frame_origin (d : PressureData) : Xl d origin = unitT ∧ W d origin = unitT := by
  have hd : D 0 = 0 := poly_ext fun i j => by rw [cf_D, cf_zero, deriv_zero_fun]
  simp [W,Xl,origin,unitT,R,du_zero,dv_zero,hd]

theorem euler_origin (d : PressureData) : HighOrder 2 (Pressure.euler d origin) := by
  have e : Pressure.euler d origin = -(q * (density d.profiles * radial d)) := by
    rw [Pressure.euler,Pu,Pv,(frame_origin d).2]
    simp only [unitT,dot,Xu,Xv,origin,du_zero,dv_zero,q]; ring
  rw [e]; exact (q_order.mul_right _).neg

theorem long_origin (d : PressureData) : degreePart (longResidual d origin) 1 = 2*u := by
  have hu : degreePart u 1 = u := by
    apply poly_ext
    intro i j
    rw [cf_degreePart, cf_u]
    split_ifs <;> first | rfl | omega
  have h : degreePart (density d.profiles * longitudinal d.profiles) 1 =
      degreePart (1 - 2*u) 1 := degreePart_eq_of_highOrder (den_long d.profiles)
  rw [longResidual, (frame_origin d).2, (frame_origin d).1, degreePart_sub,h,
    show dot unitT unitT = 1 by simp [unitT,dot],degreePart_sub,degreePart_one (by decide),
    ← scalar_two, degreePart_scalar_mul, hu]
  ring

theorem linear_NT (e : Equations d Y) (hk : ∀ l, 0 < d.k l) (h : Close 1 origin Y) :
    HighOrder 2 (Y.N - (leading d).N) ∧ HighOrder 2 (Y.T - (leading d).T) := by
  have ht := solve_T e (by decide) (by decide) (Close.refl 1 origin) h
  rw [degreePart_zero_of_highOrder (euler_origin d),mul_zero,sub_zero] at ht
  have hn := solve_N e hk (by decide) (by decide) (Close.refl 1 origin) h ht
  have hr : axial (fun l => 1/(2*d.k l)) * 2 = axial (fun l => (d.k l)⁻¹) := by
    rw [← scalar_two, scalar,axial,axial,axial,← map_mul]
    congr 1; funext l
    simp only [Pi.mul_apply]; have := hk l; field_simp
  rw [long_origin,← mul_assoc,hr,show origin.N = 0 from rfl,zero_add] at hn
  exact ⟨hn,ht⟩

theorem linear_Lv (e : Equations d Y) (hk : ∀ l, 0 < d.k l) (h : Close 1 origin Y) :
    coeff Y.L 0 1 = d.k := by
  obtain ⟨hn,ht⟩ := linear_NT e hk h
  have h0 := (centered d h).1
  have hj : coeff (jacResidual d Y) 0 0 = 0 := cf_zero_of_highOrder e.jac (by decide)
  rw [jacResidual,cf_sub,den_const,det] at hj
  simp only [cf_add,cf_mul_00,cf_sub,cf_eq_of_highOrder h0.N (by decide : 0+0 < 1),
    cf_eq_of_highOrder h0.L (by decide : 0+0 < 1),cf_eq_of_highOrder h0.T (by decide : 0+0 < 1),
    unitT,cf_zero,cf_one,mul_zero,zero_add] at hj
  rw [Xu_N,Xv_N,Xu_L,Xv_L,cf_du_10,cf_dv_01,cf_du_10,cf_dv_01,
    cf_eq_of_highOrder hn (by decide : 1+0 < 2),cf_eq_of_highOrder hn (by decide : 0+1 < 2)]
    at hj
  simp [leading,cf_axial_mul,cf_u] at hj
  funext l
  have hh := congrFun hj l
  simp only [Pi.mul_apply,Pi.one_apply,Pi.sub_apply,Pi.zero_apply] at hh
  have := hk l
  field_simp at hh
  linear_combination hh

theorem leading_forced (e : Equations d Y) (hk : ∀ l, 0 < d.k l) (h : Close 1 origin Y)
    (hu : coeff Y.L 1 0 = d.k * d.σ) : Close 2 (leading d) Y := by
  obtain ⟨hn,ht⟩ := linear_NT e hk h
  refine ⟨hn, highOrder_of_cf ?_, ht⟩
  intro i j hij
  have hs : Close 2 (leading d) (leading d) := Close.refl _ _
  rw [cf_sub]
  rcases (show i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [cf_eq_of_highOrder h.L (by decide),cf_eq_of_highOrder (leading_center d).L (by decide),
      sub_self]
  · rw [hu,cf_L10 hs,sub_self]
  · rw [linear_Lv e hk h,cf_L01 hs,sub_self]

end

end QS.DiskRows
