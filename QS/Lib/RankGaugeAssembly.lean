module

public import QS.Lib.RankGaugeLeaves

/-! Assembly of the signed strength disk with the prescribed action and potential. -/

public section

namespace QS.RankDisk.Gauge

open RankOne
open scoped ContDiff

variable {i : Input} {R : Product i} {D : Plan R} {C : Shift D} {r : ℝ}

namespace Shift.Local

theorem disk_ok (h : C.Local r) :
    IsStrengthDisk (spatial D.units i.ε '' i.U) (field D.units i.ε i.B)
      (pressure D.units i.ε i.p) (C.disk r) where
  equilibrium := i.scale D.pos
  radius_pos := h.pos
  endpoint_pos := div_pos R.pos (div_pos i.ap D.pos)
  g_pos := D.gp
  smooth := fun u hu =>
    (Valid.position_smooth (u := u) (h.valid _ hu.2)).contDiffWithinAt
  image := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,h.maps_point hu,rfl⟩
  fibers := fun _ hu _ hv => h.fibers hu hv
  closed_axis := h.closed
  smooth_axis := h.smooth_axis
  unit_speed := h.unit_speed
  curvature_pos := h.curvature
  strength_pos := fun z hz => Valid.strength_pos (u := (0,z)) (h.valid _ hz)
  strength := fun u hu => Valid.norm_field (u := u) (h.valid _ hu.2)
  area := fun u hu => Valid.area_norm (u := u) (h.valid _ hu.2)
  H_smooth := fun z hz => (h.valid z hz).hH.contDiffWithinAt
  H_zero := D.H0
  critical := D.critical
  strict := fun _ hz => h.strict hz
  H_range := fun _ hz => (h.valid _ hz).range r
  pairing_smooth := C.a_smooth r
  pressure_smooth := C.p_smooth r
  pairing_pos := fun _ hz => by
    rw [show (C.disk r).H = D.H from rfl, (h.valid _ hz).profile r]
    exact div_pos (h.valid _ hz).pair i.ap
  pairing_unit := by
    rw [← D.H0,(h.valid _ h.zero).profile r,D.pair0,div_self i.ap.ne']
  pressure_eq := fun u hu => Valid.pressure_eq (u := u) (h.valid _ hu.2) r
  speed_smooth := fun _ hz => (h.valid _ hz).hq.contDiffWithinAt
  speed_pos := fun _ hz => (h.valid _ hz).speed
  velocity := fun u hu => Valid.velocity (u := u) (h.valid _ hu.2)
  lambda_smooth := fun z hz =>
    (Valid.sLambda (u := (0,z)) (h.valid _ hz)).contDiffWithinAt
  normalized := fun _ hz => (h.valid _ hz).normalized r
  force := h.force
  covariant_l := fun u hu => Valid.time_pair (u := u) (h.valid _ hu.2) r
  covariant_x := fun u hu => Valid.x_pair (u := u) (h.valid _ hu.2)
  covariant_y := fun u hu => Valid.y_pair (u := u) (h.valid _ hu.2)
  multiplier_smooth := fun u hu =>
    (Valid.rho_smooth (u := u) (h.valid _ hu.2)).contDiffWithinAt
  multiplier_periodic := fun _ hz => h.periodic hz
  multiplier_mean := fun _ hz => h.mean hz
  transported := fun u hu => Valid.transport (u := u) (h.valid _ hu.2)
  bounds := h.bounds

theorem covers (h : C.Local r) :
    Covers i.U i.Γ i.B i.p i.Φ i.K i.Ψ i.F₀ i.A₀ i.Ψ₀ i.ε D.units (C.disk r) where
  strength_pos := i.bp
  length_pos := D.pos
  strength := i.b2
  speed := rfl
  disk := h.disk_ok
  core := C.core r
  action z hz l v := by
    change spatial D.units i.ε (C.point (l + D.g*v,z)) =
      spatial D.units i.ε (i.Φ v (original D.units i.ε (C.position (l,z))))
    rw [C.original_point]
    exact congrArg (spatial D.units i.ε) (Valid.action (u := (l,z)) (h.valid _ hz) v)
  generator u hu := by
    change D.g • fderiv ℝ C.position u (1,0) =
      spatial D.units i.ε (i.K (original D.units i.ε (C.position u)))
    rw [C.original_point]
    exact Valid.generator (u := u) (h.valid _ hu.2)
  primitive u hu := by
    change D.g * D.H u.2 =
      i.ε * D.d^2 * (i.Ψ (original D.units i.ε (C.position u)) - i.Ψ₀) / i.b
    rw [C.original_point]
    exact Valid.primitive (u := u) (h.valid _ hu.2)
  multiplier u _ := by
    change C.rho u = i.ε * i.A₀ / i.b * i.potential (original D.units i.ε (C.position u))
    rw [C.original_point]
    rfl

end Shift.Local

/-- The same disk, including the chosen gauges and phase, covers a whole
family of the supplied physical tori. Their new levels preserve their order. -/
theorem construct_with_leaves (i : Input) :
    ∃ (c : DiskScale) (d : Disk),
      Covers i.U i.Γ i.B i.p i.Φ i.K i.Ψ i.F₀ i.A₀ i.Ψ₀ i.ε c d ∧
      BoozerDisk.jet d.H 1 1 = 0 ∧ (d.data.c.InV ∨ d.data.c.InL) ∧ FullLeaves i c d := by
  obtain ⟨R⟩ := product_exists i
  obtain ⟨D⟩ := plan_exists R
  obtain ⟨C⟩ := shift_exists D
  obtain ⟨r,hr⟩ := C.radius
  exact ⟨D.units,C.disk r,hr.covers,D.normal.1,D.normal.2,hr.full_leaves⟩

theorem construct (i : Input) :
    ∃ (c : DiskScale) (d : Disk),
      Covers i.U i.Γ i.B i.p i.Φ i.K i.Ψ i.F₀ i.A₀ i.Ψ₀ i.ε c d ∧
      BoozerDisk.jet d.H 1 1 = 0 ∧ (d.data.c.InV ∨ d.data.c.InL) := by
  obtain ⟨c,d,h,hd,hb,_⟩ := construct_with_leaves i
  exact ⟨c,d,h,hd,hb⟩

end QS.RankDisk.Gauge
