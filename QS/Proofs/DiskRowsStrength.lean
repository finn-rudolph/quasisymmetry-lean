module

public import QS.Proofs.DiskRowsArea
public import QS.Lib.RankDiskReconstructComp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Low orders of the source polynomials and the reciprocal square through degree five. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

theorem cf_scalar_zero : scalar 0 = 0 := by rw [scalar_eq_ringHom, map_zero]

theorem strength_one (r : PressureProfiles) : HighOrder 1 (strength r - 1) := by
  convert ((strength_order r).of_le (by decide : 1 ≤ 2)).add highOrder_u using 1; ring

theorem binomial5 (P : Poly) :
    P^2 * (∑ a ∈ Finset.range 6, scalar ((-1:ℝ)^a * ((a:ℝ)+1)) * (P-1)^a) - 1 =
    -(P-1)^6 * (1 + 6*P) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,scalar_eq_ringHom,map_mul,map_pow,
    map_neg,map_one,map_add,map_natCast]
  ring

theorem inv_mul_sq (r : PressureProfiles) :
    HighOrder 6 (strength r ^ 2 * invStrengthSq r - 1) := by
  unfold invStrengthSq
  apply link (mul_close (same _ _) (through_sub _ _))
  rw [binomial5]
  exact ((strength_one r).pow 6).neg.mul_right _

theorem combined_one (r : PressureProfiles) : HighOrder 2 (combined r - 1) := by
  unfold combined
  dsimp only
  rw [add_sub_right_comm, add_sub_right_comm, sub_right_comm 1, sub_self, zero_sub]
  exact (((q_order.mul_left _).neg.add
    (((q_order.pow 2).of_le (by decide)).mul_left _))).add
      (((q_order.pow 3).of_le (by decide)).mul_left _)

theorem long_one (r : PressureProfiles) : HighOrder 2 (longitudinal r - 1) := by
  rw [longitudinal]
  apply link ((through_sub _ _).of_le (by decide))
  rw [sub_right_comm]
  exact (combined_one r).sub ((q_order.mul_left _).mul_right _)

theorem den_linear (r : PressureProfiles) : HighOrder 2 (density r - (1 - 2*u)) := by
  rw [density]
  apply link ((through_sub _ _).of_le (by decide))
  have h := mul_close (same 2 (invStrengthSq r)) (combined_one r)
  rw [mul_one] at h
  apply link h
  have h1 := mul_close (strength_order r) (strength_order r)
  have h2 := (inv_mul_sq r).of_le (by decide : 2 ≤ 6)
  have h3 := (highOrder_u.mul (inv_order r)).mul_left 2
  have h4 := (highOrder_u.pow 2).mul_right (invStrengthSq r)
  convert (((h2.sub (h1.mul_right (invStrengthSq r))).sub h3).sub h4) using 1; ring

theorem den_long (r : PressureProfiles) :
    HighOrder 2 (density r * longitudinal r - (1 - 2*u)) := by
  simpa only [mul_one] using mul_close (den_linear r) (long_one r)

theorem den_const (r : PressureProfiles) : coeff (density r) 0 0 = 1 := by
  rw [cf_eq_of_highOrder (density_order r) (by decide),cf_one,ite_eq_left ⟨rfl,rfl⟩]

theorem ang_const (r : PressureProfiles) : coeff (angular r) 0 0 = (fun _ => r.I₂) := by
  have h : HighOrder 2 (angular r - scalar r.I₂) := by
    rw [angular,add_assoc,add_sub_cancel_left]
    exact (q_order.mul_left _).add (((q_order.pow 2).of_le (by decide)).mul_left _)
  rw [cf_eq_of_highOrder h (by decide),cf_scalar,ite_eq_left ⟨rfl,rfl⟩]

end

end QS.DiskRows
