module

public import QS.Proofs.ParticularPlaceTilts
public import QS.Proofs.ParticularPlaceHalf
import QS.Proofs.PlaceMixtureLift
import QS.Proofs.PlaceMixtureCrossElim
import QS.Proofs.PlaceMixtureJEnd
import QS.Proofs.PlaceMixturePEnd
import QS.Proofs.PlaceMixtureKEnd

/-! The global comparison, using the common shifts and compactness. -/

public section

namespace QS.PressurePlace.Orbit

open scoped WithZero

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)
  {v : Valuation (d.germField s) ℤᵐ⁰}

include a

open Pole

/-- Common leading residues at spin poles, up to bounded terms. -/
theorem spin_lift {r g : ℂ} (hf : All (d.coord s 0) fun v =>
    Sp d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) r g) :
    ∃ l α, All (d.coord s 0) fun v => Spin.Lift v d.profiles.n r g l α
      (d.coord s 0) (d.germX s) (d.coord s 2) (d.coord s 3) :=
  a.spin_lift_of_tests ⟨LiftJet.Cross.fifth_zero,LiftJet.Cross.half_zero⟩ hf

/-- Exclusion of spin poles using the identities for the norm and mixed term. -/
theorem spin_test {r g l α μ β : ℂ} (hf : All (d.coord s 0) fun v =>
    Sp d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) r g)
    (hg : d.coord s 2 ^ 2 + d.coord s 3 ^ 2 =
      algebraMap ℂ (d.germField s) g * (d.coord s 0) ^ 2 + algebraMap ℂ (d.germField s) l *
        Spin.param d.profiles.n (d.coord s 0) (d.germX s) + algebraMap ℂ (d.germField s) μ)
    (he : Spin.mixed d.profiles.n (d.coord s 0) (d.germX s) (d.coord s 2) (d.coord s 3) =
      -algebraMap ℂ (d.germField s) ((1 + r) * (d.profiles.n : ℂ) ^ 2) * (d.coord s 0) ^ 2 +
        algebraMap ℂ (d.germField s) α * Spin.param d.profiles.n (d.coord s 0) (d.germX s) +
        algebraMap ℂ (d.germField s) β) : False :=
  LiftJet.Spin.at_end (l := l) (α := α) (μ := μ) (β := β) a a.finite_data
    ⟨LiftJet.Cross.fifth_zero,LiftJet.Cross.half_zero⟩ LiftJet.Spin.Pull.final_test hf ⟨hg,he⟩

theorem no_spin {r g : ℂ} (hf : All (d.coord s 0) fun v =>
    Sp d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) r g) : False := by
  obtain ⟨l, α, hl⟩ := a.spin_lift hf
  obtain ⟨μ, β, hg, he⟩ := Spin.relations a.finite_data a.motion hl
  exact a.spin_test (α := α) hf hg he

/-- The three comparisons for the half-speed case after ruling out the first alternative. -/
theorem half_residual
    (hb : SomeAt (d.coord s 0) (fun v =>
      B d.profiles v (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) ∧
      Half (delta d.profiles) (Ccoef d.profiles)))
    (hf : (SomeAt (d.coord s 0) fun v =>
      Fst d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3)) ∨
      (SomeAt (d.coord s 0) fun v => ∃ y,
        Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) y))
    (ht : ThreeRows (dCoef d.profiles) (Hcoef d.profiles) (Wcoef d.profiles)) : False :=
  a.half_cases hb hf ht

theorem half_mixture
    (hb : SomeAt (d.coord s 0) (fun v =>
      B d.profiles v (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) ∧
      Half (delta d.profiles) (Ccoef d.profiles)))
    (hf : (SomeAt (d.coord s 0) fun v =>
      Fst d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3)) ∨
      (SomeAt (d.coord s 0) fun v => ∃ y,
        Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) y)) : False := by
  apply a.half_residual hb hf
  obtain ⟨v, hv, hk, h, hh⟩ := hb
  apply half_three hh (a.half_shift hv hk h.1 hh)
  rcases hf with ⟨_, _, _, f⟩ | ⟨_, _, _, y, f⟩
  · exact .inl f.1
  exact .inr ⟨y, f.1⟩

/-- Mixed finite spin limits. -/
theorem finite_mixture
    (hf : SomeAt (d.coord s 0) fun v =>
      Fst d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3))
    (hl : SomeAt (d.coord s 0) fun v => ∃ y,
      Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) y) : False :=
  a.finite_cases hf hl

theorem pole (hv : IsPlace v) (hk : 1 < v (d.coord s 0)) :
    BoundedInfinity v d.profiles (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) := by
  rcases Pole.choice a.local_list a.half_mixture a.finite_mixture with
    h | h | ⟨_, h⟩ | ⟨_, _, h⟩
  · exact h v hv hk
  · exact (a.no_fast h).elim
  · exact (a.no_linear h).elim
  · exact (a.no_spin h).elim

end QS.PressurePlace.Orbit
