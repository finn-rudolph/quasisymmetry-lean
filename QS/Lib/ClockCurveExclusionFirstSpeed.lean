module

public import QS.Lib.ClockCurveExclusionTiltPole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Full speed. A regular first correction in the logarithmic
derivative implies the same precision in k relative to z. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock IntermediateField

noncomputable section

def firstSpeed (u : Curve) := u.k*(u.P-c (Complex.I*u.n))

theorem speed_D (u : Curve) :
    u.firstSpeed = derivative ℂ u.k-c (Complex.I*u.n)*u.k := by
  rw [firstSpeed,P,mul_sub,mul_div_cancel₀ _ u.nk,mul_comm u.k]

namespace EndPlace

variable {u : Curve} (w : EndPlace u) {κ t : ℂ}

theorem leading_k (hk : w.o u.k = w.o u.z) :
    ∃ κ : ℂ, κ ≠ 0 ∧ w.small (u.k/u.z-c κ) := by
  have he : w.o (u.k/u.z) = 0 := by rw [w.law.div u.nk u.nz,hk,sub_self]
  obtain ⟨κ,h⟩ := w.residue (u.mem_E.mp (div_mem u.state.1 u.E_z))
    (show u.k/u.z ∈ w.reg from Or.inr he.ge) u.nz w.pole.ne
  refine ⟨κ,?_,h⟩
  rintro rfl
  rw [map_zero,sub_zero] at h
  exact (h.resolve_left (div_ne_zero u.nk u.nz)).ne he.symm

theorem regular_k (hk : w.small (u.k/u.z-c κ)) (hp : u.firstSpeed ∈ w.reg) :
    u.k-c κ*u.z ∈ w.reg := by
  let y := u.k/u.z-c κ
  have he : u.k-c κ*u.z = y*u.z := by
    unfold y
    rw [sub_mul,div_mul_cancel₀ _ u.nz]
  rw [he]
  by_cases hz : y = 0
  · rw [hz,zero_mul]; exact w.reg.zero_mem
  obtain ⟨hn,ho⟩ := w.derivative_exact (x := y)
    (sub_mem (div_mem u.state.1 u.E_z) (C_mem _ _)) hz (hk.resolve_left hz).ne'
  have hd : derivative ℂ y*u.z = u.firstSpeed := by
    unfold y
    rw [map_sub,derivative_C,div_eq_mul_inv,derivative_mul,derivative_inv u.nz,u.speed_D,u.Dz]
    have hu := u.nz
    field_simp
    ring
  rw [← hd] at hp
  have hl := (w.mem.mp hp).resolve_left (mul_ne_zero hn u.nz)
  rw [w.law.mul _ _ hn u.nz,ho] at hl
  exact Or.inr (by rw [w.law.mul _ _ hz u.nz]; exact hl)

theorem correction_k (hk : w.small (u.k/u.z-c κ)) (ht : t ≠ 0)
    (hp : u.firstSpeed ∈ w.reg) :
    ∃ L : ℂ, w.small (c u.n*u.k+c (t*(-u.n*κ/t))*u.z+c (t*L)) := by
  obtain ⟨s,hs⟩ := w.residue (u.mem_E.mp (sub_mem u.state.1 (mul_mem (C_mem _ κ) u.E_z)))
    (w.regular_k hk hp) u.nz w.pole.ne
  refine ⟨-u.n*s/t,?_⟩
  convert hs.mul (w.const u.n) using 1
  rw [mul_div_cancel₀ _ ht,mul_div_cancel₀ _ ht,map_mul,map_neg,map_mul,map_neg]
  ring

end EndPlace

end

end QS.ClockCurve.Curve
