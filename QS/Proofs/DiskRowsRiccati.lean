module

public import QS.Proofs.DiskRowsLinear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The order-zero curl is Riccati. Rewrite it in the shifted variables of the rows. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {d : PressureData} {Y : Triple}

theorem lead_N10 (d : PressureData) :
    coeff (leading d).N 1 0 = (fun l => (d.k l)⁻¹) := by
  simp [leading, cf_axial_mul, cf_u]

theorem lead_WN01 (d : PressureData) :
    coeff (W d (leading d)).N 0 1 =
      -(d.τ * d.k) - (fun _ => d.profiles.n) * (fun l => (d.k l)⁻¹) := by
  have h := Close.refl 2 (leading d)
  simp only [W,Xl,cf_sub,cf_add,cf_D,cf_mul_01,cf_rot00,cf_rot01,
    cf_N01 h, cf_L01 h, lead_N10, cf_speed, deriv_zero_fun]
  rw [show (leading d).T = 0 from rfl]; simp [cf_axial,cf_zero]; ring

theorem lead_WL10 (d : PressureData) :
    coeff (W d (leading d)).L 1 0 =
      deriv (d.k*d.σ) + d.τ * (fun l => (d.k l)⁻¹) + (fun _ => d.profiles.n) * d.k := by
  have h := Close.refl 2 (leading d)
  simp only [W,Xl,cf_add,cf_D,cf_mul_10,cf_rot00,cf_rot10,
    cf_L01 h, cf_L10 h, lead_N10, cf_speed, mul_zero, zero_add]
  simp [cf_axial]

theorem curl_const (d : PressureData) :
    coeff (du (density d.profiles * (v * radial d + u * angular d.profiles)) -
      dv (density d.profiles * (u * radial d - v * angular d.profiles))) 0 0 =
        (fun _ => 2*d.profiles.I₂) := by
  simp only [cf_sub,cf_du_10,cf_dv_01,cf_mul_10,cf_mul_01,cf_add,cf_u_mul_zero,
    cf_v_mul_zero,ang_const,den_const]
  funext l
  simp [cf_v,cf_u]; ring

theorem riccati (e : Equations d Y) (h : d.RegularOn Set.univ)
    (hlin : Close 2 (leading d) Y) : d.RiccatiOn Set.univ := by
  have he := e.col (by decide : 1 ≤ 5) (by decide : 0 < 1)
  rw [col_stable d (leading_center d) hlin (by decide), cf_column d _ (by decide),curl_eq] at he
  have hx := Close.refl 2 (leading d)
  rw [Nat.cast_one,show (1:ℕ)-1-0=0 by decide] at he
  rw [cf_sub,curl_const d,cf_add,cf_add] at he
  simp only [skew,cf_sub,cf_mul_00,cf_du_10,cf_dv_01,lead_WN01,lead_WL10,cf_WL01 hx,
    lead_N10,cf_N01 hx,cf_L10 hx,cf_L01 hx,show (leading d).T = 0 from rfl,
    cf_zero,mul_zero,sub_zero,add_zero] at he
  intro l hl
  have ha := congrFun he l
  have hk := h.positive l hl
  have dk := (contDiffOn_univ.mp h.curvature).differentiable (by simp) l
  have ds := (contDiffOn_univ.mp h.tilt).differentiable (by simp) l
  simp only [Pi.mul_apply,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.zero_apply] at ha
  rw [deriv_mul dk ds] at ha
  rw [PressureData.kSq]
  field_simp at ha ⊢
  linear_combination ha

theorem rates (h : d.RegularOn Set.univ) (hr : d.RiccatiOn Set.univ) :
    d.RatesOn Set.univ := by
  intro l hl
  have hk := h.positive l hl
  have ds := (contDiffOn_univ.mp h.tilt).differentiable (by simp) l
  constructor
  · rw [PressureData.pD,add_sub_cancel_right,mul_div_cancel₀ _ hk.ne']
  · have hh := hr l hl
    have dx : deriv d.x l = -d.profiles.n * deriv d.σ l :=
      (ds.hasDerivAt.const_mul _).deriv
    rw [dx,PressureData.x,PressureData.Yc,PressureData.kSq]
    rw [PressureData.kSq] at hh
    field_simp at hh ⊢
    linear_combination -d.profiles.n * hh

end

end QS.DiskRows
