module

public import QS.Defs.RankOneDisk
public import QS.Defs.AxialData
public import QS.Defs.Rotation
import QS.Proofs.OneCircleSimilar
import QS.Proofs.OneCircleAxis
import QS.Proofs.ClosedFrenetCircle

/-! The circle in physical units from constant normalized Frenet data
(`statements/RankOneCircle.md`).

Let `c, d` be units and a strength disk covering the filling with sign `ε = ±1`, and suppose
the normalized axis `γ = d.axis` has constant curvature `κ₀ > 0` and constant torsion `τ₀`.
The physical curve `η l = S⁻¹ γ(c.d l) = c.d⁻¹ • ε • γ(c.d l)` has period `2πg/c.d`, image
`Γ`, tangent `ε γ'(c.d ·) = B/|B|`, curvature `c.d κ₀` and torsion `ε c.d τ₀`.
`ClosedFrenetCircle`, applied to `η` itself, gives zero torsion and the whole circle of radius
`(c.d κ₀)⁻¹`. Only its first conjunct is needed. -/

public section

namespace QS.OneCircle

open RankOne

variable {U Γ : Set E3} {B : E3 → E3} {p : E3 → ℝ} {Φ : ℝ → E3 → E3} {K : E3 → E3}
  {Ψ : E3 → ℝ} {F₀ A₀ Ψ₀ ε : ℝ} {c : DiskScale} {d : Disk}

/-- The normalized axis has constant Frenet data with the disk period. -/
theorem axis_hasConstantFrenetData (cov : Covers U Γ B p Φ K Ψ F₀ A₀ Ψ₀ ε c d) {κ₀ τ₀ : ℝ}
    (hκ : 0 < κ₀) (hk : ∀ l, Frenet.curvature d.axis l = κ₀)
    (hτ : ∀ l, Frenet.torsion d.axis l = τ₀) :
    HasConstantFrenetData d.axis d.period κ₀ τ₀ where
  period_pos := cov.disk.closed_axis.period_pos
  periodic := cov.disk.closed_axis.periodic
  regularity := cov.disk.smooth_axis.of_le (by simp)
  unit_speed := cov.disk.unit_speed
  curvature_pos := hκ
  curvature_eq := hk
  torsion_eq := hτ

/-- **The physical tangent is `B/|B|`,** in both orientations. -/
theorem deriv_physical_eq_fieldTangent (cov : Covers U Γ B p Φ K Ψ F₀ A₀ Ψ₀ ε c d)
    (hε : ε = 1 ∨ ε = -1) (l : ℝ) :
    deriv (fun l => c.d⁻¹ • (ε • d.axis (c.d * l))) l =
      fieldTangent B (c.d⁻¹ • (ε • d.axis (c.d * l))) := by
  rw [deriv_similar cov.length_pos.ne']
  simp only [fieldTangent]
  symm
  apply normalize_pos_smul (mul_pos cov.strength_pos (speed_pos cov.disk))
  · rw [norm_smul, Real.norm_eq_abs, abs_sign hε, one_mul, cov.disk.unit_speed]
  · rw [← original_apply, field_original c cov.strength_pos.ne' hε B, field_axis cov.disk,
      smul_smul, smul_smul]
    congr 1
    ring

/-- **The physical circle from constant normalized Frenet data.** The curvature is `c.d κ₀`;
the normalized torsion `τ₀` vanishes as well. -/
theorem physical_circle (cov : Covers U Γ B p Φ K Ψ F₀ A₀ Ψ₀ ε c d) (hε : ε = 1 ∨ ε = -1)
    {κ₀ τ₀ : ℝ} (hκ : 0 < κ₀) (hk : ∀ l, Frenet.curvature d.axis l = κ₀)
    (hτ : ∀ l, Frenet.torsion d.axis l = τ₀) :
    τ₀ = 0 ∧ ∃ o e : E3,
      IsAxisCircle Γ o e (c.d * κ₀)⁻¹ ∧
      IsClosedCurve (fun l => c.d⁻¹ • (ε • d.axis (c.d * l))) (d.period / c.d) ∧
      Set.range (fun l => c.d⁻¹ • (ε • d.axis (c.d * l))) = Γ ∧
      (∀ l, deriv (fun l => c.d⁻¹ • (ε • d.axis (c.d * l))) l =
        fieldTangent B (c.d⁻¹ • (ε • d.axis (c.d * l)))) ∧
      HasConstantFrenetData (fun l => c.d⁻¹ • (ε • d.axis (c.d * l))) (d.period / c.d)
        (c.d * κ₀) 0 := by
  have hd := cov.length_pos
  have hγ := axis_hasConstantFrenetData cov hκ hk hτ
  have hη := hasConstantFrenetData_similar hd hε hγ
  have hrange : Set.range (fun l => c.d⁻¹ • (ε • d.axis (c.d * l))) = Γ := by
    rw [range_similar hd.ne', cov.core]
    exact original_image_spatial c hd.ne' hε Γ
  obtain ⟨h0, ⟨o, e, hcirc, -⟩, -⟩ := ClosedFrenetCircle.proof.1 _ _ _ _ hη
  have hτ0 : τ₀ = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (mul_ne_zero (sign_ne_zero hε) hd.ne')
    · exact h
  refine ⟨hτ0, o, e, hrange ▸ hcirc, isClosedCurve_similar hd hε cov.disk.closed_axis, hrange,
    deriv_physical_eq_fieldTangent cov hε, ?_⟩
  rw [← h0]
  exact hη

end QS.OneCircle
