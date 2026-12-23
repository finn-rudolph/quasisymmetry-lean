module

public import QS.Proofs.CoreFormalJets
import QS.Lib.FrenetPlanar
import Mathlib.Tactic.Module

/-! The horizontal cylinder frame at general points near the core. -/

@[expose] public section
noncomputable section
namespace QS.CoreFormal.Tube
open scoped ContDiff Topology

variable (F : Tube)

abbrev az := rotationField F.o F.n
abbrev Field := {W : E3 → E3 // ContDiffOn ℝ ∞ W F.U}

def G : F.S := ⟨fun x => inner ℝ (F.radial x) (F.radial x),
  (F.radial_smooth.inner ℝ F.radial_smooth).contDiffOn⟩

def P (W : F.Field) : F.S := ⟨fun x => inner ℝ (F.radial x) (W.val x),
  F.radial_smooth.contDiffOn.inner ℝ W.property⟩

def T (W : F.Field) : F.S := ⟨fun x => inner ℝ (F.az x) (W.val x),
  (contDiff_rotationField F.o F.n).contDiffOn.inner ℝ W.property⟩

def Z (W : F.Field) : F.S := ⟨fun x => inner ℝ F.n (W.val x),
  contDiffOn_const.inner ℝ W.property⟩

theorem G_eq (x : E3) : F.ev x F.G = ‖F.radial x‖ ^ 2 := real_inner_self_eq_norm_sq (F.radial x)
theorem P_eq (x : E3) (W : F.Field) :
    F.ev x (F.P W) = inner ℝ (F.radial x) (W.val x) := rfl
theorem T_eq (x : E3) (W : F.Field) :
    F.ev x (F.T W) = inner ℝ (F.az x) (W.val x) := rfl
theorem Z_eq (x : E3) (W : F.Field) :
    F.ev x (F.Z W) = inner ℝ F.n (W.val x) := rfl

theorem n_sq : inner ℝ F.n F.n = 1 := by rw [real_inner_self_eq_norm_sq, F.circle.1, one_pow]

theorem radial_perp (x : E3) : inner ℝ F.n (F.radial x) = 0 := by
  rw [radial, inner_sub_right, real_inner_smul_right, F.n_sq, mul_one, sub_self]

theorem az_eq (x : E3) : F.az x = cross F.n (F.radial x) := by
  rw [radial, cross_sub_right', cross_smul_right', cross_self_eq_zero, smul_zero, sub_zero]
  rfl

theorem az_perp (x : E3) : inner ℝ F.n (F.az x) = 0 := by
  rw [F.az_eq, real_inner_comm, inner_cross_self_left]

theorem radial_az (x : E3) : inner ℝ (F.radial x) (F.az x) = 0 := by
  rw [F.az_eq, real_inner_comm, inner_cross_self_right]

theorem rot_az (x : E3) : cross F.n (F.az x) = -F.radial x := by
  rw [F.az_eq, cross_cross_eq, F.radial_perp, F.n_sq, zero_smul, one_smul, zero_sub]

theorem az_sq (x : E3) : inner ℝ (F.az x) (F.az x) = F.ev x F.G := by
  rw [real_inner_self_eq_norm_sq, F.az_eq, F.G_eq, norm_cross_of_perp F.circle.1]
  rw [real_inner_comm, F.radial_perp]

theorem radial_core {x : E3} (hx : x ∈ F.Γ) : F.radial x = x - F.o := by
  rw [radial, real_inner_comm, perp_of_mem F.circle hx, zero_smul, sub_zero]

theorem g_core {x : E3} (hx : x ∈ F.Γ) : F.ev x F.G = F.r ^ 2 := by
  rw [F.G_eq, F.radial_core hx, norm_of_mem F.circle hx]

theorem near {f : F.S}
    (h : ∀ x ∈ F.U, F.ev x F.G ≠ 0 → F.ev x f = 0) : F.LocalZero f := by
  intro x hx
  have hu := F.op.mem_nhds (F.sub hx)
  have hne : F.G.val x ≠ 0 := by
    change F.ev x F.G ≠ 0
    rw [F.g_core hx]
    exact pow_ne_zero _ F.circle.2.1.ne'
  filter_upwards [hu, (F.diff F.G (F.sub hx)).continuousAt.eventually_ne hne] with y hy hn
  exact h y hy hn

def sectionAt (x : E3) : Set E3 :=
  {w | inner ℝ (w - (0 : E3)) F.n = 0 ∧ ‖w - (0 : E3)‖ = ‖F.radial x‖}

theorem section_circle {x : E3} (hn : F.ev x F.G ≠ 0) :
    IsAxisCircle (F.sectionAt x) 0 F.n ‖F.radial x‖ := by
  refine ⟨F.circle.1, norm_pos_iff.mpr ?_, rfl⟩
  intro h
  simp [F.G_eq, h] at hn

theorem mem_section (x : E3) : F.radial x ∈ F.sectionAt x := by
  simp only [sectionAt, Set.mem_ofPred_eq, sub_zero, and_true]
  rw [real_inner_comm, F.radial_perp]

theorem decompose {x : E3} (hn : F.ev x F.G ≠ 0) (w : E3) :
    F.ev x F.G • w = inner ℝ (F.radial x) w • F.radial x + inner ℝ (F.az x) w • F.az x +
      (F.ev x F.G * inner ℝ F.n w) • F.n := by
  have he := frame_expand (F.section_circle hn) (F.mem_section x) w
  simp only [sub_zero, rotationField, ← F.az_eq, ← F.G_eq] at he
  conv_lhs => rw [he]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn]
  rfl

theorem trace {x : E3} (hn : F.ev x F.G ≠ 0) (L : E3 →L[ℝ] E3)
    (ht : ∑ i : Fin 3, L (EuclideanSpace.single i 1) i = 0) :
    inner ℝ (F.radial x) (L (F.radial x)) + inner ℝ (F.az x) (L (F.az x)) +
      F.ev x F.G * inner ℝ F.n (L F.n) = 0 := by
  have he := trace_circle_frame (F.section_circle hn) (F.mem_section x) L
  simp only [ht, sub_zero, rotationField, ← F.az_eq, ← F.G_eq] at he
  field_simp at he
  rw [zero_mul] at he
  exact he.symm

theorem apply_field {x : E3} (hx : x ∈ F.U) (hn : F.ev x F.G ≠ 0) (W : F.Field) (f : F.S) :
    F.ev x F.G * fderiv ℝ f.val x (W.val x) =
      F.ev x (F.P W) * F.ev x (F.X f) + F.ev x (F.T W) * F.ev x (F.D f) +
      F.ev x F.G * F.ev x (F.Z W) * F.ev x (F.Y f) := by
  have h := congrArg (fderiv ℝ f.val x) (F.decompose hn (W.val x))
  rw [F.X_in hx, F.D_in hx, F.Y_in hx, F.P_eq, F.T_eq, F.Z_eq]
  simpa only [map_add, map_smul, smul_eq_mul] using h

theorem field_diff {x : E3} (hx : x ∈ F.U) (W : F.Field) : DifferentiableAt ℝ W.val x :=
  (W.property.contDiffAt (F.op.mem_nhds hx)).differentiableAt (by simp)

theorem p_deriv {x : E3} (hx : x ∈ F.U) (W : F.Field) (w : E3) :
    fderiv ℝ (F.P W).val x w =
      inner ℝ (F.radial x) (fderiv ℝ W.val x w) +
      inner ℝ (w - inner ℝ F.n w • F.n) (W.val x) := by
  have hd := (F.radial_smooth.differentiable (by simp) x).hasFDerivAt.inner ℝ
    (F.field_diff hx W).hasFDerivAt
  rw [← F.radial_deriv x]
  change fderiv ℝ (fun y => inner ℝ (F.radial y) (W.val y)) x w = _
  rw [hd.fderiv]
  simp

theorem t_deriv {x : E3} (hx : x ∈ F.U) (W : F.Field) (w : E3) :
    fderiv ℝ (F.T W).val x w =
      inner ℝ (F.az x) (fderiv ℝ W.val x w) + inner ℝ (cross F.n w) (W.val x) := by
  have hd := (hasFDerivAt_rotationField F.o F.n x).inner ℝ (F.field_diff hx W).hasFDerivAt
  change fderiv ℝ (fun y => inner ℝ (rotationField F.o F.n y) (W.val y)) x w = _
  rw [hd.fderiv]
  simp [az, crossL_apply]

theorem z_deriv {x : E3} (hx : x ∈ F.U) (W : F.Field) (w : E3) :
    fderiv ℝ (F.Z W).val x w = inner ℝ F.n (fderiv ℝ W.val x w) := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) F.n x).inner ℝ (F.field_diff hx W).hasFDerivAt
  change fderiv ℝ (fun y => inner ℝ F.n (W.val y)) x w = _
  rw [hd.fderiv]
  simp

end QS.CoreFormal.Tube
