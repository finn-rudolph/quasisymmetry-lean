module

public import QS.Statements.SingularDefectBounds
import QS.Proofs.AngularDefect
import QS.Proofs.SingularDefectRank
import QS.Proofs.SingularDefectNilpotent
import QS.Proofs.SingularDefectRelative

/-! `SingularDefectBounds` gives defect bounds near a singular critical orbit.

* First half (`SingularDefect.zero_speed_critical`): off the core `∇Ψ = a(s) ∇s`, so a zero of
  the speed is a critical point whose Hessian `∇s ⊗ d(a ∘ s)` has rank at most one.
* Second half at a critical point `x` of rank at most one: an orbit product at `x` with
  `q ≠ 0` and `D(Z/q)(0)² = 0` (`SingularDefect.nilpotent_product`); in it `AngularDefect` gives
  `h` and `r_h` smooth, transported by `B` and of zero action mean on `U`, and the relative
  flatness estimate (`SingularDefect.relative_bound_of_product`) bounds each by every power of
  `|dΨ|` on a neighbourhood of the orbit. The two neighbourhoods are intersected and the
  constants added. -/

open QS QS.SingularDefect

public theorem QS.SingularDefectBounds.proof : QS.SingularDefectBounds := by
  intro U Γ B p s I hF Φ K Ψ A a hX
  refine ⟨zero_speed_critical hF.label hX.regular, fun x hx hcrit hrank => ?_⟩
  have hN := nilpotent_product hF hX hx hcrit hrank
  refine ⟨?_, hN⟩
  obtain ⟨X, q, j, Z, hXp, hP, hq, hnil⟩ := hN
  have hId := (QS.AngularDefect.proof.2 U Γ B p s I hF Φ K Ψ A a hX).1
  have hU : IsOpen U := hF.equilibrium.isOpen
  intro m n
  obtain ⟨W₁, hW₁, hO₁, hW₁U, C₁, hC₁, hb₁⟩ :=
    relative_bound_of_product hU hX.action hX.primitive hXp hP hq hnil
      hId.defect_smooth hId.defect_transport hId.defect_mean m n
  obtain ⟨W₂, hW₂, hO₂, -, C₂, hC₂, hb₂⟩ :=
    relative_bound_of_product hU hX.action hX.primitive hXp hP hq hnil
      hId.potential_smooth hId.potential_transport hId.potential_mean m n
  refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, Set.subset_inter hO₁ hO₂,
    Set.inter_subset_left.trans hW₁U, C₁ + C₂, add_pos hC₁ hC₂, fun y hy => ?_⟩
  have h1 := hb₁ y hy.1
  have h2 := hb₂ y hy.2
  linarith [add_mul C₁ C₂ (‖fderiv ℝ Ψ y‖ ^ n)]
