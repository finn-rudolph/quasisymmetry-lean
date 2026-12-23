module

public import QS.Proofs.AngularHOneProjection
import QS.Proofs.AngularHOneCheck

/-! The common H1 conclusion. The closed calculation is
`System.direct`, with no stored coefficient table. -/

public section

namespace QS.AngularHOne

theorem checked : Checked := by
  have h := System.direct
  rw [System.test,Bool.and_eq_true,Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem project {A : Type} [CommRing A] [Algebra ℂ A]
    {p : Frame A} {r : Profile} {D : Derivation ℂ A A} {W : A} {χ : A →ₐ[ℂ] ℂ}
    (g : p.Point χ) (m : p.Laws D r W) : p.Projection χ r.d :=
  Frame.projection checked g m

end QS.AngularHOne
