module

public import QS.Proofs.PlaceZeroSignedQuarticGerm
public import QS.Proofs.PlaceZeroSignedQuarticLimit
public import QS.Proofs.PlaceZeroSignedOne
public import QS.Proofs.ParticularPlaceGrowth
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Use C₄₂ only on the surviving opposite-sign candidate. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero

open scoped LaurentSeries WithZero
open Cert Rows Face QS.PressurePlace.SignedZero.Quartic

noncomputable section

variable {d : PressureData} {U : Set ℝ} {s : ℝ} {v : Valuation (d.germField s) ℤᵐ⁰}

theorem profile_real {j : ℂ} (hj : j ^ 2 = -1) :
    constants d s 35 ^ 2 - 3 * j * constants d s 26 = 0 →
      constants d s 26 = 0 ∧ constants d s 35 = 0 := by
  intro he
  change (d.profiles.I₂ : ℂ) ^ 2 - 3 * j * (d.profiles.b 1 1 : ℂ) = 0 at he
  have hs : ((d.profiles.I₂ ^ 2 : ℝ) : ℂ) =
      ((0 : ℝ) : ℂ) + j * ((3 * d.profiles.b 1 1 : ℝ) : ℂ) := by
    push_cast
    linear_combination he
  obtain ⟨hB, hI⟩ := real_sign hj hs
  change (d.profiles.b 1 1 : ℂ) = 0 ∧ (d.profiles.I₂ : ℂ) = 0
  norm_num at hB hI
  simp [hB, hI]

/-- The two large inputs are separate. The row represents the unrestricted
quartic coefficient, and its signed initial form has the stated value. -/
theorem exceptional_of_checks {P : CPoly}
    (hC : ∀ l ∈ U, PressureInput.val (QS.PressurePlace.Quartic.expanded d) l P =
      120 * Pressure.C d 4 2 l)
    (he : checkE P = true) (a : Orbit d U s) (hv : IsPlace v) (hk : v (d.coord s 0) < 1)
    {J A : ℂ} {R q : d.germField s} (hp : R + q = d.coord s 2)
    (hq : q + q = d.coord s 2 - algebraMap ℂ (d.germField s) J * d.coord s 3)
    (ex : Exceptional a.curve v (constants d s) J (d.germX s) R q A) : False := by
  rw [checkE, Bool.and_eq_true, Bool.and_eq_true] at he
  have hz := jetE_zero a.reg a.mem a.part a.curve (P := P)
    (fun l hl => by rw [hC l hl, (a.rows.2 l hl).1, mul_zero])
  have hn : extra d s 2 * extra d s 3 = 1 := a.constants_inverse
  let t := d.germX s - algebraMap ℂ (d.germField s) (-J * extra d s 2) / d.coord s 0 ^ 2
  have H := project_zero (t := t) a.motion.nk hn ex.sign hp hq ex.hb ex.hi ex.ha
    (by rfl) (by rfl) rfl he.1.1 hz
  exact candidate_false (N := 120) (by decide) hn ex.sign ex.nz he.1.2 he.2
    (candidate_chart a.motion.nk hv hk ex.slope ex.tilt ex.rate ex.small) H

end

end QS.PressurePlace.SignedZero
