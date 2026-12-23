module

public import QS.Lib.IndependentClockExclusionRapidEquations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The normalized Riccati and transport equations for coefficient
computations through degree six. -/

@[expose] public section

namespace QS.ClockExclusion.Series

open PowerSeries

noncomputable section

variable {K : Type*} [Field K] (y : ℕ → K)

def state (i : ℕ) : K⟦X⟧ := PowerSeries.mk fun j =>
  if j = 0 then (if i = 1 then 1 else if i < 3 then 0 else y (16+i))
  else y (Series.code i (j-1))

def tiltRhs :=
  (state y 0)^2 + C (y 2 ^ 2) * (1-C (y 1 ^ 4)*X^4)*X^2 +
    C (2*y 2*y 1^2)*state y 2*X^3

def tiltLhs :=
  state y 1 * (state y 0 - PowerSeries.derivative (state y 0)*X)

def pair (m i : ℕ) := ∀ j ≤ 5,
  coeff j (state y 1 * PowerSeries.derivative (state y i)) =
    coeff j (C ((m:K)*y 2)*state y (i+1)) ∧
  coeff j (state y 1 * PowerSeries.derivative (state y (i+1))) =
    coeff j (-C ((m:K)*y 2)*state y i)

structure Kinematics : Prop where
  k : y 0*y 1 = 1
  n : y 2*y 3 = 1
  root : y 0^2 = -4
  tilt : ∀ j ≤ 6, coeff j (tiltLhs y) = coeff j (tiltRhs y)
  first : pair y 1 3
  second : pair y 2 5

end
end QS.ClockExclusion.Series

namespace QS.ClockExclusion.Rapid

open ActiveClock MomentField Site PowerSeries Series

noncomputable section

variable {u : Site} (w : Rapid u)

theorem state_val {i : ℕ} (hi : i < 9) : state w.env i = w.series (w.source i) := by
  ext j
  rw [state,coeff_mk]
  cases j with
  | succ j => rw [ite_eq_right (by omega),Nat.add_sub_cancel,w.env_code hi]
  | zero =>
    rw [ite_eq_left rfl,coeff_zero_eq_constantCoeff_apply,
      show constantCoeff (w.series (w.source i)) = u.res (w.source i) from w.dev.start _]
    unfold source
    split_ifs <;> first | omega | exact w.resX.symm | exact w.resU.symm |
      exact w.resV.symm | exact w.env_low (by omega)

theorem stateX : state w.env 0 = w.series w.X₀ := w.state_val (by decide)
theorem stateV : state w.env 1 = w.series w.V₀ := w.state_val (by decide)
theorem stateU : state w.env 2 = w.series w.U₀ := w.state_val (by decide)

theorem env0 : w.env 0 = u.constant w.κ := by rw [w.env_low (by decide),w.input_zero]; rfl
theorem env1 : w.env 1 = u.constant w.κ⁻¹ := by rw [w.env_low (by decide),w.input_one]; rfl
theorem env2 : w.env 2 = u.constant u.N := by
  rw [w.env_low (by decide)]
  have he : w.input 2 = u.scalar u.N := Subtype.ext (by
    rw [w.input_other (by decide)]
    exact ActiveClock.taylor_const _ _)
  rw [he]; rfl

theorem reg_riccati : u.Δ w.X₀*w.Z+w.V₀*w.X₀ =
    w.X₀^2 + u.scalar (u.N^2)*(1-u.scalar (w.κ⁻¹^4)*w.Z^4)*w.Z^2 +
    u.scalar (2*u.N*w.κ⁻¹^2)*w.U₀*w.Z^3 := by
  apply Subtype.ext
  change w.δ w.X+w.V*w.X =
    w.X^2+c (u.N^2)*(1-c (w.κ⁻¹^4)*w.z^4)*w.z^2+c (2*u.N*w.κ⁻¹^2)*w.U*w.z^3
  rw [w.riccati]
  unfold Site.lower Site.W U
  simp only [map_mul,map_pow,map_inv₀,map_ofNat,show c u.N = u.n from rfl,← w.k]
  field_simp [u.kn,w.nz]
  ring

theorem series_riccati : tiltLhs w.env = tiltRhs w.env := by
  have he := congrArg w.series w.reg_riccati
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,w.const,w.delta,w.z_eq] at he
  simp only [tiltLhs,tiltRhs,w.env1,w.env2,w.stateX,w.stateV,w.stateU,map_pow,map_ofNat,map_mul]
  convert he using 1
  ring

end
end QS.ClockExclusion.Rapid
