module

public import QS.Proofs.AlgStarTests
public import QS.Proofs.AlgStarPath
public import QS.Proofs.AlgStarN

/-! Apply the common star tests to the actual germs of `ParticularAlgebraicity`. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.Path

open StarSeries

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K] {d : PressureData} {J : Set ℝ}
    {s : ℝ} {h : Chart d J s} {u : Signed (polar h)}
    {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular} (p : Path f χ (residual d s) K)

theorem star_laws (g : u.Star χ) : p.sectionInput.Laws :=
  p.section_laws g (p.n_reduced p.section_flow)

theorem star_constraints (g : u.Star χ)
    (hd : (Compute.check 23 && Compute.pole) = true) :
    Constraints p.slots p.sectionInput.d p.sectionInput.h :=
  p.sectionInput.constraints (p.section_center g) p.section_flow (p.star_laws g) hd

theorem star_axes (g : u.Star χ)
    (hd : (Compute.check 23 && Compute.pole) = true) : p.slots.Axes :=
  p.sectionInput.axis_tests (p.section_center g) p.section_flow (p.star_laws g) hd

end

end QS.ParticularAlg.Fast.Branch.Signed.Path
