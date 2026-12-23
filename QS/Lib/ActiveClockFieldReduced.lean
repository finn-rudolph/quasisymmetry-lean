module

public import QS.Lib.ActiveClockFieldQuadratic
public import QS.Lib.RowLiftRowC
public import QS.Lib.RowLiftRowM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reduced C and M equations on the formal Laurent data. -/

@[expose] public section

namespace QS.ActiveClock

open Pressure LaurentSeries TaylorField RowLift Cert

noncomputable def IsDerivative.intDeriv {K : Type*} [Field K] {D : K → K}
    (h : IsDerivative D) : Derivation ℤ K K :=
  let f : K →+ K := ⟨⟨D, h.zero⟩, h.add⟩
  Derivation.mk' f.toIntLinearMap fun a b => by
    change D (a * b) = a * D b + b * D a
    rw [h.mul]
    ring

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}

theorem jet_n (d : PressureData) (s : ℝ) :
    jetVars d s 2 = HahnSeries.C (d.profiles.n : ℂ) := taylor_const _ _

theorem jet_advance (f : ℝ → ℝ) (s : ℝ) (n : ℕ) :
    laurentD.intDeriv (taylorAt (deriv^[n] f) s) = taylorAt (deriv^[n + 1] f) s := by
  rw [Function.iterate_succ_apply', taylor_deriv]
  rfl

theorem jet_fixed (c s : ℝ) :
    laurentD.intDeriv (taylorAt (fun _ => c) s) = 0 := by
  change derivative ℂ _ = _
  rw [taylor_const, derivative_C]

theorem jet_model (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r) :
    Model (jetVars d s) laurentD.intDeriv := by
  have hk := taylor_ne_zero (hr.positive s hs).ne'
  have hn := HahnSeries.C_ne_zero (Γ := ℤ) (Complex.ofReal_ne_zero.mpr hr.transverse)
  have h1 := oscillator_D hr hs (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  have h2 := oscillator_D hr hs (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, map_mul, map_ofNat] at h1 h2
  have hi : jetVars d s 3 = (HahnSeries.C (d.profiles.n : ℂ))⁻¹ := by
    change taylorAt (fun _ => d.profiles.n⁻¹) s = _
    rw [taylor_const, Complex.ofReal_inv, map_inv₀]
  refine ⟨?_, ?_, ?_, jet_advance d.pD s 0, jet_advance d.pD s 1, jet_advance d.pD s 2,
    jet_advance d.pD s 3, jet_advance d.pD s 4, jet_advance d.pD s 5,
    jet_advance d.Yc s 0, jet_advance d.Yc s 1, jet_advance d.Yc s 2,
    jet_advance d.Yc s 3, jet_advance d.Yc s 4, jet_advance d.Yc s 5,
    ?_, ?_, ?_, ?_, jet_fixed _ _, jet_fixed _ _, jet_fixed _ _, jet_fixed _ _,
    jet_fixed _ _, jet_fixed _ _, jet_fixed _ _, jet_fixed _ _, jet_fixed _ _,
    jet_fixed _ _, jet_fixed _ _, ?_, ?_⟩
  · change derivative ℂ (taylorAt d.k s) = -taylorAt d.k s * taylorAt d.x s +
      taylorAt d.k s * taylorAt d.pD s
    rw [D_k hr hs]
    ring
  · rw [jet_k_inv hr hs]
    change derivative ℂ (taylorAt d.k s)⁻¹ = _ * taylorAt d.x s - _ * taylorAt d.pD s
    rw [laurentD.inv, D_k hr hs]
    field_simp
    ring
  · rw [jet_k_inv hr hs, jet_n]
    change derivative ℂ (taylorAt d.x s) = -_ * _ + _ * taylorAt d.Yc s + _ + taylorAt d.x s ^ 2
    rw [D_x hr hs h]
    ring
  · rw [jet_n]; exact h1.1
  · rw [jet_n]; exact h1.2
  · rw [jet_n]
    change derivative ℂ (taylorAt (d.modes.a 2 2) s) = _ * taylorAt (d.modes.b 2 2) s
    rw [h2.1]
    ring
  · rw [jet_n]; exact h2.2
  · rw [jet_k_inv hr hs]; exact mul_inv_cancel₀ hk
  · rw [hi, jet_n]; exact mul_inv_cancel₀ hn

structure Reduced {K : Type*} [CommRing K] (y : ℕ → K) : Prop where
  q : eval y jet_Q2_0 = 0
  c : eval y jet_C_0 = 0
  m : eval y jet_M_0 = 0

theorem reduced (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (he : PilotEquations d s) : Reduced (jetVars d s) := by
  have hM := jet_model hr hs h
  have h₁ := row_C_model _ _ hM
  have h₂ := row_M_model _ _ hM
  have hc : eval (jetVars d s) mult_C_4 = -1 := by simp [mult_C_4, mono_zero]
  have hm : eval (jetVars d s) mult_M_6 = -1 := by simp [mult_M_6, mono_zero]
  simp only [he.q2, he.c32, he.q3, map_zero, mul_zero, zero_add, hc, hm] at h₁ h₂
  exact ⟨he.q2, (mul_eq_zero.mp h₁).resolve_left (neg_ne_zero.mpr one_ne_zero),
    (mul_eq_zero.mp h₂).resolve_left (neg_ne_zero.mpr one_ne_zero)⟩

end QS.ActiveClock
