module

public import QS.Lib.ClockCurveExclusionFramePoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Disk rows in the regular frame. The truncation in the radial
term is the one in ActiveClockFieldRows. -/

public section

namespace QS.ClockCurve.Curve.ZeroFrame

open Pressure ActiveClock TaylorField LaurentSeries
open scoped ContDiff

variable {u : Curve} {w : EndPlace u} {j : ℂ} {X : Triple} {m n : ℕ}
  (a : ZeroFrame w j)

include a

theorem alongL : FramePair w j 0 (axial u.d.k) := by
  have h : Normal w j 0 u.d.k := by
    refine ⟨contDiffAt_const,a.curvature.1,?_,?_⟩ <;>
      simp only [Pi.zero_def, taylor_const, Complex.ofReal_zero, map_zero, mul_zero, add_zero,
        zero_mem]
    exact (div_self u.nk).symm ▸ (one_mem w.ring)
  simpa only [axial, map_zero] using FramePair.axial_pair h

theorem alongN : FramePair w j (axial u.d.k) 0 := by
  have h : Normal w j u.d.k 0 := by
    refine ⟨a.curvature.1,contDiffAt_const,mul_mem a.curvature.2 a.curvature.2,?_⟩
    rw [Pi.zero_def, taylor_const, Complex.ofReal_zero, map_zero, zero_add,
      show taylorAt u.d.k u.s = u.k from rfl, mul_div_cancel_right₀ _ u.nk]
    exact scalar_mem _ _
  simpa only [axial, map_zero] using FramePair.axial_pair h

theorem tilted : Normal w j (fun l => (u.d.k l)⁻¹) (u.d.k * u.d.σ) := by
  have hk := a.curvature.1
  have hs := u.hr.tilt.contDiffAt (u.hr.isOpen.mem_nhds u.hs)
  have hn := (u.hr.positive _ u.hs).ne'
  refine ⟨hk.inv hn,hk.mul hs,?_,?_⟩
  · rw [taylor_inv hk hn, show taylorAt u.d.k u.s = u.k from rfl, mul_inv_cancel₀ u.nk]
    exact one_mem _
  · rw [Pi.mul_def, taylor_mul hk hs, taylor_inv hk hn, show taylorAt u.d.k u.s = u.k from rfl]
    convert a.sigma using 1
    have he := u.nk
    rw [K]
    field_simp

theorem half_tilted :
    Normal w j (fun l => 1 / (2*u.d.k l)) (u.d.k * (fun l => u.d.σ l / 2)) := by
  convert a.tilted.scale (constant_mem (1/2)) using 1
  · ext l
    simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv]
    ring
  · ext l
    simp only [Pi.mul_apply]
    ring

theorem leading_mem : FrameOver w j (leading u.d) := by
  refine ⟨?_, zero_mem _⟩
  have h := ((FramePair.axial_pair a.tilted).mul disk_u).add (a.alongL.mul disk_v)
  change FramePair w j (axial (fun l => (u.d.k l)⁻¹) * Pressure.u) (axial u.d.k * (axial u.d.σ * Pressure.u + Pressure.v))
  convert h using 1 <;> simp only [axial, map_mul] <;> ring

theorem xl (h : FrameOver w j X) : FrameOver w j (Xl u.d X) := by
  refine ⟨?_,sub_mem (add_mem (one_mem _) (disk_D w.stable h.tan)) (h.normal.first a)⟩
  convert (h.normal.connect a).add (a.alongN.mul h.tan) using 1 <;> simp only [Xl] <;> ring

theorem move (h : FrameOver w j X) : FrameOver w j (W u.d X) :=
  ⟨(a.xl h).normal.add (h.normal.rot.mul (disk_speed _)),
    add_mem (a.xl h).tan (mul_mem (disk_speed _) (disk_R h.tan))⟩

theorem long_mem (h : FrameOver w j X) : longResidual u.d X ∈ disk w.ring u.s ⊤ :=
  sub_mem ((a.move h).dot_mem a (a.xl h)) (mul_mem (disk_density _) (disk_longitudinal _))

theorem jac_mem (h : FrameOver w j X) : jacResidual u.d X ∈ disk w.ring u.s ⊤ :=
  sub_mem (h.xu.det_mem h.xv (a.xl h)) (disk_density _)

variable (b : ThroughModes u.d w.ring u.s n)

include b

theorem pu (h : FrameOver w j X) : Pu u.d X ∈ disk w.ring u.s ↑(n + 1) :=
  sub_mem (disk_all ((a.move h).dot_mem a h.xu))
    (mul_mem (disk_all (disk_density _))
      (sub_mem (disk_X_mul (disk_radial b) 0) (mul_mem disk_v (disk_all (disk_angular _)))))

theorem pv (h : FrameOver w j X) : Pv u.d X ∈ disk w.ring u.s ↑(n + 1) :=
  sub_mem (disk_all ((a.move h).dot_mem a h.xv))
    (mul_mem (disk_all (disk_density _))
      (add_mem (disk_X_mul (disk_radial b) 1) (mul_mem disk_u (disk_all (disk_angular _)))))

theorem euler_mem (h : FrameOver w j X) : Pressure.euler u.d X ∈ disk w.ring u.s ↑(n + 1) :=
  add_mem (mul_mem disk_u (a.pu b h)) (mul_mem disk_v (a.pv b h))

theorem terminal_mem (h : FrameOver w j X) (hm : m ≤ n + 1) :
    terminal u.d X m ∈ disk w.ring u.s ⊤ :=
  mul_mem (disk_scalar _) (disk_part
    (sub_mem (disk_pderiv_low (a.pv b h) 0) (disk_pderiv_low (a.pu b h) 1))
    (WithTop.coe_le_coe.mpr (by omega : m - 1 ≤ n)))

theorem column_mem (h : FrameOver w j X) (hm : m ≤ n + 1) (i : ℕ) :
    column u.d X m i ∈ germs w.ring u.s := disk_coeff (a.terminal_mem b h hm) _ _

end QS.ClockCurve.Curve.ZeroFrame
