module

public import QS.Defs.RankOneDisk
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! The axis of the strength disk of `RankOneDisk` and the change of units back to physical space
(`statements/RankOneCircle.md`).

On the axis `z = 0` the velocity equation of `IsStrengthDisk` reads `B (γ l) = q(0) • γ' l`,
since `∇H(0) = 0` and the strength `1 + x` is one there (`field_axis`). The normalized field
is `ε b₀⁻¹ B(S⁻¹ ·)` with `S⁻¹ u = d⁻¹ ε u`, so `B (S⁻¹ u) = ε b₀ • B_new u`
(`field_original`) in both orientations `ε = ±1`. -/

public section

namespace QS.OneCircle

open RankOne

theorem isOpen_base (d : Disk) : IsOpen d.base :=
  isOpen_lt (by fun_prop) continuous_const

theorem isOpen_domain (d : Disk) : IsOpen d.domain := isOpen_univ.prod (isOpen_base d)

theorem zero_mem_base {d : Disk} (h : 0 < d.radius) : (0 : ℝ × ℝ) ∈ d.base := by
  show (0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2 < d.radius ^ 2
  simp only [Prod.fst_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  exact pow_pos h 2

theorem axis_mem_domain {d : Disk} (h : 0 < d.radius) (l : ℝ) :
    ((l, 0) : ℝ × ℝ × ℝ) ∈ d.domain :=
  ⟨Set.mem_univ _, zero_mem_base h⟩

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : Disk}

theorem hasDerivAt_axis (h : IsStrengthDisk U B p d) (l : ℝ) :
    HasDerivAt d.axis (d.Xl (l, 0)) l := by
  have hX : DifferentiableAt ℝ d.X (l, 0) :=
    (h.smooth.differentiableOn (by simp)).differentiableAt
      ((isOpen_domain d).mem_nhds (axis_mem_domain h.radius_pos l))
  have hc : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ × ℝ)) ((1, 0) : ℝ × ℝ × ℝ) l :=
    (hasDerivAt_id' l).prodMk (hasDerivAt_const l (0 : ℝ × ℝ))
  exact hX.hasFDerivAt.comp_hasDerivAt l hc

theorem deriv_axis (h : IsStrengthDisk U B p d) (l : ℝ) : deriv d.axis l = d.Xl (l, 0) :=
  (hasDerivAt_axis h l).deriv

theorem speed_pos (h : IsStrengthDisk U B p d) : 0 < d.q 0 :=
  h.speed_pos 0 (zero_mem_base h.radius_pos)

/-- **The field on the normalized axis.** -/
theorem field_axis (h : IsStrengthDisk U B p d) (l : ℝ) :
    B (d.axis l) = d.q 0 • deriv d.axis l := by
  have hv := h.velocity (l, 0) (axis_mem_domain h.radius_pos l)
  have hY : d.Y 0 = d.q 0 • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
    ext <;> simp [Disk.Y, Disk.Hx, Disk.Hy, h.critical]
  rw [deriv_axis h]
  show B (d.X (l, 0)) = _
  rw [hv]
  simp only [Prod.fst_zero, add_zero, one_pow, one_smul, hY, map_smul, Disk.Xl]

/-! ### Units and orientation -/

variable {ε : ℝ}

theorem sign_sq (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 := by
  rcases hε with rfl | rfl <;> norm_num

theorem original_apply (c : DiskScale) (ε : ℝ) (u : E3) :
    original c ε u = c.d⁻¹ • (ε • u) := rfl

theorem original_spatial (c : DiskScale) (hc : c.d ≠ 0) (hε : ε = 1 ∨ ε = -1) (u : E3) :
    original c ε (spatial c ε u) = u := by
  simp only [original, spatial, DiskScale.original, DiskScale.dilate, smul_smul]
  rw [show c.d⁻¹ * (ε * (ε * c.d)) = 1 by
    rw [show c.d⁻¹ * (ε * (ε * c.d)) = (ε * ε) * (c.d⁻¹ * c.d) by ring, sign_sq hε, one_mul,
      inv_mul_cancel₀ hc], one_smul]

theorem original_image_spatial (c : DiskScale) (hc : c.d ≠ 0) (hε : ε = 1 ∨ ε = -1)
    (Γ : Set E3) : original c ε '' (spatial c ε '' Γ) = Γ := by
  rw [Set.image_image]
  simp only [original_spatial c hc hε, Set.image_id']

/-- **The physical field from the normalized one,** in both orientations. -/
theorem field_original (c : DiskScale) (hb : c.b₀ ≠ 0) (hε : ε = 1 ∨ ε = -1) (B : E3 → E3)
    (y : E3) : B (original c ε y) = (ε * c.b₀) • field c ε B y := by
  simp only [field, DiskScale.field, smul_smul]
  rw [show ε * c.b₀ * (ε * c.b₀⁻¹) = 1 by
    rw [show ε * c.b₀ * (ε * c.b₀⁻¹) = (ε * ε) * (c.b₀ * c.b₀⁻¹) by ring, sign_sq hε,
      mul_inv_cancel₀ hb, one_mul], one_smul]
  rfl

/-- A positive multiple of a unit vector normalizes to it. -/
theorem normalize_pos_smul {v w : E3} {a : ℝ} (ha : 0 < a) (hw : ‖w‖ = 1) (hv : v = a • w) :
    ‖v‖⁻¹ • v = w := by
  rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hw, mul_one, smul_smul,
    inv_mul_cancel₀ ha.ne', one_smul]

end QS.OneCircle
