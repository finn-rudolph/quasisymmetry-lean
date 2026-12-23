module

public import QS.Statements.DefiniteCircle
public import QS.Statements.ClosedFrenetCircle
public import QS.Statements.DefiniteBoozerDisk
public import QS.Statements.RadialTransport
public import QS.Statements.PressureRows
public import QS.Statements.PressureP5Rigidity
import QS.Proofs.PressureP6Pi
import QS.Proofs.DefiniteDiskScale
import QS.Proofs.OneCircleSimilar

/-! The gauge preserves the normalized axis. Transfer its constant Frenet data to physical
arclength and apply `ClosedFrenetCircle` there. The length scale is positive for both signs of
the primitive. -/

namespace QS

/-- Use the single family of pairs supplied with the physical rows in `PressureRows`.
The translation in `RadialTransport` fixes the disk center at each arclength. -/
private theorem normalizedData (transport : RadialTransport) (rows : PressureRows)
    (rigid : ∀ d : PressureData, d.RegularOn Set.univ → d.CompatibleOn Set.univ →
      Pressure.P6 d Set.univ → d.ConstantOn Set.univ)
    {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}
    (hd : IsBoozerDisk U B p d) : ∃ k τ, HasConstantFrenetData d.axis d.period k τ := by
  obtain ⟨f, V, hf, change, gauge⟩ := (transport _ _ _ _ hd).2.1
  obtain ⟨pairs, _, reg, compat, _, _, _, _, _, h6⟩ := rows.1 _ _ _ _ hf gauge
  obtain ⟨k, τ, _, fixed⟩ :=
    rigid (f.rowData pairs) reg compat h6
  have axis : f.axis = d.axis := by
    funext l
    have mem := DefiniteDisk.axis_mem_domain hf.flux_pos l
    simpa [BoozerDisk.axis, BoozerDisk.turn, BoozerDisk.ψ, BoozerDisk.q, change.origin]
      using! (change.change (l, 0) mem).1
  have hk : 0 < k := (fixed 0 trivial).1 ▸ hf.curvature_pos 0
  refine ⟨k, τ, hd.closed_axis.period_pos, hd.closed_axis.periodic,
    hd.smooth_axis.of_le (by simp), hd.unit_speed, hk, ?_, ?_⟩
  · rw [← axis]
    exact fun l => (fixed l trivial).1
  · rw [← axis]
    exact fun l => (fixed l trivial).2.1

/-- At the center the Jacobian is one and the angular part of W vanishes.
Thus the normalized velocity is the physical field divided by its norm. -/
private theorem axisTangent {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}
    {c : DiskScale} {d : BoozerDisk} (hd : IsBoozerDisk U (c.field B) p d)
    (hb : 0 < c.b₀) (l : ℝ) :
    deriv d.axis l = fieldTangent B (c.original (d.axis l)) := by
  have mem := DefiniteDisk.axis_mem_domain hd.flux_pos l
  have field : c.field B (d.axis l) = deriv d.axis l := by
    rw [(DefiniteDisk.hasDerivAt_axis hd.smooth hd.flux_pos l).deriv, BoozerDisk.axis,
      hd.contravariant _ mem, hd.jacobian _ mem]
    simp [BoozerDisk.ψ, BoozerDisk.q, hd.longitudinal_unit, hd.angular_zero, hd.axial_strength,
      BoozerDisk.W]
  have physical : B (c.original (d.axis l)) = c.b₀ • deriv d.axis l := by
    rw [← field, DiskScale.field, smul_inv_smul₀ hb.ne']
  rw [fieldTangent, physical, norm_smul, Real.norm_of_nonneg hb.le, hd.unit_speed, mul_one,
    inv_smul_smul₀ hb.ne']

/-- The similarity lemmas of `RankOneCircle` apply with spatial sign +1.
In physical units the period is 2πg/d and the curvature is d times k. -/
public theorem DefiniteCircle.of_physical_rows (close : ClosedFrenetCircle)
    (disk : DefiniteBoozerDisk) (transport : RadialTransport)
    (rows : PressureRows) (rigid : ∀ d : PressureData, d.RegularOn Set.univ → d.CompatibleOn Set.univ →
      Pressure.P6 d Set.univ → d.ConstantOn Set.univ) : DefiniteCircle := by
  intro U Γ B p s I fill Φ K Ψ A a F₀ A₀ Ψ₀ ε core sig
  obtain ⟨c, d, hd, cover⟩ := disk U Γ B p s I fill Φ K Ψ A a F₀ A₀ Ψ₀ ε core sig
  obtain ⟨k, τ, data⟩ := normalizedData transport rows rigid hd
  let η (l : ℝ) := c.original (d.axis (c.d * l))
  have pos := cover.length_pos
  have sign : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have fren : HasConstantFrenetData η (d.period / c.d) (c.d * k) (c.d * τ) := by
    simpa only [η, DiskScale.original, one_smul, one_mul] using
      OneCircle.hasConstantFrenetData_similar pos sign data
  have closed : IsClosedCurve η (d.period / c.d) := by
    simpa only [η, DiskScale.original, one_smul] using
      OneCircle.isClosedCurve_similar pos sign hd.closed_axis
  have image : Set.range η = Γ := by
    simpa only [η, DiskScale.original, one_smul, cover.core, Set.image_image, DiskScale.dilate,
      inv_smul_smul₀ pos.ne', Set.image_id'] using OneCircle.range_similar pos.ne' 1 d.axis
  have velocity : deriv η = fun l => deriv d.axis (c.d * l) := by
    simpa only [η, DiskScale.original, one_smul] using OneCircle.deriv_similar pos.ne' 1 d.axis
  obtain ⟨zero, ⟨o, e, circle, _⟩, _⟩ := close.1 _ _ _ _ fren
  refine ⟨o, e, c.d * k, η, d.period / c.d, image ▸ circle, closed, image, ?_, zero ▸ fren⟩
  rw [velocity]
  exact fun l => axisTangent hd cover.strength_pos (c.d * l)

/-- Apply `PressureP5Rigidity` to the very pairs supplied by `PressureRows` on the normalized disk. -/
public theorem DefiniteCircle.of_companions (close : ClosedFrenetCircle)
    (disk : DefiniteBoozerDisk) (transport : RadialTransport)
    (rows : PressureRows) (rigid : PressureP5Rigidity) : DefiniteCircle :=
  DefiniteCircle.of_physical_rows close disk transport rows fun d reg compat h6 =>
    rigid d Set.univ Set.univ_nonempty isPreconnected_univ reg compat ⟨h6.1, h6.pi⟩

end QS
