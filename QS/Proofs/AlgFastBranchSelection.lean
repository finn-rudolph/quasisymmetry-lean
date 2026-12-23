module

public import QS.Proofs.AlgFastBranchModel
public import QS.Proofs.AlgFastBranchSecondary
import QS.Proofs.AlgSignedLift

/-! Select the desired invariant curve on the signed surface and
produce the fast frame, starting from the principal directions. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open Pressure

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {u : Signed (polar h)} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}

/-- Signed monomial reduction for N/(Gp⁵). -/
theorem signed_lift (u : Signed (polar h)) :
    ∃ m F, u.Lifted (residual d s) m F := by
  have f : u.Regular := ⟨u.horizon.algebraMap_mem (d.profiles.n : ℂ),
    (accelerations u).1,(accelerations u).2⟩
  exact ⟨0,_,NRow.lifted f⟩

theorem path (f : u.Regular) (hs : OnSurface (polar h)) (hv : PoleBound (residual d s))
    (g : u.Site χ) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), Nonempty (Path f χ (residual d s) K) := by
  have e := (core f).fixed g
  exact e.path hs (fun _ v => v.entries (core f) (middle_row v)) hv (signed_lift _)

theorem select (hs : OnSurface (polar h))
    (hv : PoleBound (residual d s)) (g : u.Star χ) : HasFrame d s := by
  have f : u.Regular := ⟨u.horizon.algebraMap_mem (d.profiles.n : ℂ),
    (accelerations u).1,(accelerations u).2⟩
  obtain ⟨K,hK,hA,⟨p⟩⟩ := path f hs hv (.inl g)
  rcases p.first g with l|⟨ψ,hψ⟩
  · exact l.arrive f.val hs
  obtain ⟨L,hL,hB,⟨q⟩⟩ := path f hs hv (.inr hψ)
  exact (q.second hψ).arrive f.val hs

end

end QS.ParticularAlg.Fast.Branch.Signed
