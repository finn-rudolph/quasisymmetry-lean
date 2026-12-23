module

public import QS.Statements.PeriodicMomentRigidity_witness
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Stationary data `w ≡ 4E`, `x = y ≡ 0`, `m ≡ h`: both moments are constant,
so both left sides vanish and the two means absorb the forcing. -/

namespace QS

open scoped ContDiff

private theorem witness_S (E : ℝ) :
    Moments.S E (fun _ => (0 : ℝ)) (fun _ => 0) = fun _ => 0 := by
  funext s
  simp [Moments.S, Moments.r]

private theorem witness_T (E g lam C W h : ℝ) :
    Moments.T E g lam C (fun _ => W) (fun _ => 0) (fun _ => 0) (fun _ => h) =
      fun _ => Moments.G E g lam (fun _ => W) (fun _ => 0) (fun _ => 0) 0 / W := by
  funext s
  simp [Moments.T, Moments.G, witness_S]

public theorem PeriodicMomentRigidity_witness.proof : PeriodicMomentRigidity_witness := by
  intro L E g lam C p₀ p₁ p₂ p₃ h hL hE W α β
  have hW : 0 < W := by simp only [W]; linarith
  refine
    { period_pos := hL
      w_periodic := fun _ => rfl
      x_periodic := fun _ => rfl
      y_periodic := fun _ => rfl
      m_periodic := fun _ => rfl
      w_smooth := contDiff_const
      x_smooth := contDiff_const
      y_smooth := contDiff_const
      m_smooth := contDiff_const
      w_pos := fun _ => hW
      energy_pos := hE
      w_deriv := fun s => by simp
      m_deriv := fun s => by simp
      energy := fun s => by simp only [Moments.r, W]; ring
      first := fun s => by simp [witness_S, α]
      second := fun s => by rw [witness_T]; simp [β] }

end QS
