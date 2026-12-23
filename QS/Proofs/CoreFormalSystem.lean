module

public import QS.Proofs.CoreFormalEquations
import QS.Proofs.CoreFormalModes

/-! Apply the induction to the projected Euclidean data and recover the
ambient derivatives of both W and the averaged defect. -/

namespace QS.CoreFormal.Tube.System
variable {F : Tube} (S : F.System)

private theorem transport_row :
    F.LocalZero (F.T S.B * F.D S.h + F.P S.B * F.X S.h + F.G * F.Z S.B * F.Y S.h) := by
  apply F.near
  intro x hx hn
  have h := F.apply_field hx hn S.B S.h
  rw [S.transport x hx, mul_zero] at h
  simp only [map_add, map_mul]
  linarith only [h]

private theorem potential_row :
    F.LocalZero (F.G * (S.h - F.D S.H) - (F.P S.W * F.X S.H + F.T S.W * F.D S.H +
      F.G * F.Z S.W * F.Y S.H)) := by
  apply F.near
  intro x hx hn
  have he := S.potential x hx
  rw [map_add, ← F.D_in hx] at he
  simp only [map_sub, map_mul, map_add]
  rw [← F.apply_field hx hn, ← he]
  ring

private theorem invariant_row :
    F.LocalZero (F.G * F.D S.A + F.P S.W * F.X S.A + F.T S.W * F.D S.A +
      F.G * F.Z S.W * F.Y S.A) := by
  apply F.near
  intro x hx hn
  have he := S.invariant x hx
  rw [map_add, ← F.D_in hx] at he
  simp only [map_mul, map_add]
  have h := F.apply_field hx hn S.W S.A
  linear_combination F.ev x F.G * he - h

private noncomputable def rows : F.Rows where
  u := F.P S.W
  v := F.T S.W
  z := F.Z S.W
  p := F.P S.B
  t := F.T S.B
  q := F.G * F.Z S.B
  g := F.G
  h := S.h
  H := S.H
  A := S.A
  τ := S.c * F.r ^ 2
  ρ := F.r ^ 2
  τ_ne := mul_ne_zero S.cn (pow_ne_zero _ F.circle.2.1.ne')
  ρ_ne := pow_ne_zero _ F.circle.2.1.ne'
  tv := fun _ hx => S.tv hx
  gv := fun _ hx => F.g_core hx
  ya := fun x hx => by rw [F.Y_in (F.sub hx), S.norm x hx]
  u0 := ord_one fun x hx => by rw [F.P_eq, S.W0 x hx, inner_zero_right]
  v0 := ord_one fun x hx => by rw [F.T_eq, S.W0 x hx, inner_zero_right]
  z0 := ord_one fun x hx => by rw [F.Z_eq, S.W0 x hx, inner_zero_right]
  p0 := ord_one fun x hx => by
    rw [F.P_eq, S.B0 x hx, real_inner_smul_right, F.radial_az, mul_zero]
  q0 := ord_one fun x hx => by
    rw [map_mul, F.Z_eq, S.B0 x hx, real_inner_smul_right, F.az_perp, mul_zero, mul_zero]
  h0 := ord_one S.h0
  trace := fun _ hx => S.trace hx
  div := F.near fun x hx hn => F.div_row _ hx hn (S.divW x hx)
  radial := S.radial
  vertical := S.vertical
  angular := S.angular
  transport := S.transport_row
  commute := S.commute_row
  potential := S.potential_row
  invariant := S.invariant_row

public theorem flat {x : E3} (hx : x ∈ F.Γ) (m : ℕ) :
    iteratedFDeriv ℝ m S.W.val x = 0 ∧ iteratedFDeriv ℝ m S.h.val x = 0 := by
  have a := S.rows.all m
  have b := S.rows.all (m+1)
  exact ⟨field_ambient (W := S.W) a.u a.v a.z hx, b.h.ambient hx⟩

end QS.CoreFormal.Tube.System
