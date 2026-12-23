module

public import QS.Proofs.CoreFormalFirstJets
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module

/-! Smooth scalars and three commuting derivatives: horizontal dilation X, vertical
translation Y and rotation D. No angular coordinate or choice of cut is needed. -/

@[expose] public section
noncomputable section
namespace QS.CoreFormal
open scoped ContDiff Topology

structure Tube where
  U : Set E3
  Γ : Set E3
  o : E3
  n : E3
  r : ℝ
  op : IsOpen U
  sub : Γ ⊆ U
  circle : IsAxisCircle Γ o n r

namespace Tube
variable (F : Tube)

def scalars : Subring (E3 → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ f F.U}
  zero_mem' := contDiffOn_const
  one_mem' := contDiffOn_const
  add_mem' := fun hf hg => ContDiffOn.add hf hg
  mul_mem' := fun hf hg => ContDiffOn.mul hf hg
  neg_mem' := fun hf => ContDiffOn.neg hf

abbrev S := ↥F.scalars

def ev (x : E3) : F.S →+* ℝ := (Pi.evalRingHom _ x).comp F.scalars.subtype

theorem smooth (f : F.S) : ContDiffOn ℝ ∞ f.val F.U := f.property

theorem diff (f : F.S) {x : E3} (hx : x ∈ F.U) : DifferentiableAt ℝ f.val x :=
  ((F.smooth f).contDiffAt (F.op.mem_nhds hx)).differentiableAt (by simp)

/-- Only values on the open set are used. Extending each derivative by zero
outside it makes the algebraic identities hold as equalities of functions. -/
def dl (v : E3 → E3) (hv : ContDiff ℝ ∞ v) : F.S →+ F.S := by
  classical
  let L : F.S → E3 → ℝ := fun f x => if x ∈ F.U then fderiv ℝ f.val x (v x) else 0
  have hs (f : F.S) : ContDiffOn ℝ ∞ (L f) F.U := by
    refine (((F.smooth f).fderiv_of_isOpen F.op (by simp)).clm_apply hv.contDiffOn).congr ?_
    intro x hx
    simp [L, hx]
  refine ⟨⟨fun f => ⟨L f, hs f⟩, ?_⟩, ?_⟩
  · apply Subtype.ext
    funext x
    change L 0 x = 0
    simp [L]
  · intro f g
    apply Subtype.ext
    funext x
    change L (f + g) x = L f x + L g x
    by_cases hx : x ∈ F.U
    · simp [L, hx, show (f + g).val = f.val + g.val from rfl,
        fderiv_add (F.diff f hx) (F.diff g hx)]
    · simp [L, hx]

theorem dl_in {v : E3 → E3} {hv : ContDiff ℝ ∞ v} {x : E3} (hx : x ∈ F.U) (f : F.S) :
    F.ev x (F.dl v hv f) = fderiv ℝ f.val x (v x) := by
  classical
  change (if x ∈ F.U then _ else _) = _
  rw [ite_eq_left hx]

theorem dl_out {v : E3 → E3} {hv : ContDiff ℝ ∞ v} {x : E3} (hx : x ∉ F.U) (f : F.S) :
    F.ev x (F.dl v hv f) = 0 := by
  classical
  change (if x ∈ F.U then _ else _) = _
  rw [ite_eq_right hx]

theorem ev_ext {f g : F.S} (h : ∀ x, F.ev x f = F.ev x g) : f = g :=
  Subtype.ext (funext h)

theorem dl_mul {v : E3 → E3} {hv : ContDiff ℝ ∞ v} (f g : F.S) :
    F.dl v hv (f * g) = F.dl v hv f * g + f * F.dl v hv g := by
  apply F.ev_ext
  intro x
  by_cases hx : x ∈ F.U
  · simp only [map_add, map_mul, F.dl_in hx]
    change fderiv ℝ (f.val * g.val) x (v x) =
      fderiv ℝ f.val x (v x) * g.val x + f.val x * fderiv ℝ g.val x (v x)
    rw [fderiv_mul (F.diff f hx) (F.diff g hx)]
    simp [mul_comm, add_comm]
  · simp only [map_mul, map_add, F.dl_out hx, zero_mul, mul_zero, add_zero]

theorem dl_comm {v w : E3 → E3} {hv : ContDiff ℝ ∞ v} {hw : ContDiff ℝ ∞ w}
    (h : ∀ x, fderiv ℝ v x (w x) = fderiv ℝ w x (v x)) (f : F.S) :
    F.dl v hv (F.dl w hw f) = F.dl w hw (F.dl v hv f) := by
  apply F.ev_ext
  intro x
  by_cases hx : x ∈ F.U
  · have hf := (F.smooth f).contDiffAt (F.op.mem_nhds hx)
    have hs := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    have hd := ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have eq (u : E3 → E3) (hu : ContDiff ℝ ∞ u) (a : E3) :
        fderiv ℝ (F.dl u hu f).val x a =
          fderiv ℝ (fderiv ℝ f.val) x a (u x) + fderiv ℝ f.val x (fderiv ℝ u x a) := by
      have he : (F.dl u hu f).val =ᶠ[𝓝 x] (fun y => fderiv ℝ f.val y (u y)) :=
        Filter.eventually_of_mem (F.op.mem_nhds hx) fun _ hy => F.dl_in (hv := hu) hy f
      rw [he.fderiv_eq, (hd.clm_apply (hu.differentiable (by simp) x).hasFDerivAt).fderiv]
      simp [add_comm]
    rw [F.dl_in hx, F.dl_in hx, eq, eq, h, hs (v x) (w x)]
  · rw [F.dl_out hx, F.dl_out hx]

def radial (x : E3) := x - F.o - inner ℝ F.n (x - F.o) • F.n

theorem radial_smooth : ContDiff ℝ ∞ F.radial := by
  unfold radial
  exact (contDiff_id.sub contDiff_const).sub
    ((contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).smul contDiff_const)

theorem radial_deriv (x v : E3) : fderiv ℝ F.radial x v = v - inner ℝ F.n v • F.n := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const F.o
  have h := hd.sub (((hasFDerivAt_const (𝕜 := ℝ) F.n x).inner ℝ hd).smul_const F.n)
  change fderiv ℝ ((fun y => id y - F.o) - fun y => inner ℝ F.n (id y - F.o) • F.n) x v = _
  rw [h.fderiv]
  simp

def X := F.dl F.radial F.radial_smooth
def Y := F.dl (fun _ => F.n) contDiff_const
def D := F.dl (rotationField F.o F.n) (contDiff_rotationField F.o F.n)

theorem X_in {x : E3} (hx : x ∈ F.U) (f : F.S) :
    F.ev x (F.X f) = fderiv ℝ f.val x (F.radial x) := F.dl_in hx f
theorem Y_in {x : E3} (hx : x ∈ F.U) (f : F.S) :
    F.ev x (F.Y f) = fderiv ℝ f.val x F.n := F.dl_in hx f
theorem D_in {x : E3} (hx : x ∈ F.U) (f : F.S) :
    F.ev x (F.D f) = fderiv ℝ f.val x (rotationField F.o F.n x) := F.dl_in hx f

theorem X_mul (f g : F.S) : F.X (f * g) = F.X f * g + f * F.X g := F.dl_mul f g
theorem Y_mul (f g : F.S) : F.Y (f * g) = F.Y f * g + f * F.Y g := F.dl_mul f g
theorem D_mul (f g : F.S) : F.D (f * g) = F.D f * g + f * F.D g := F.dl_mul f g

theorem XY (f : F.S) : F.X (F.Y f) = F.Y (F.X f) := by
  apply F.dl_comm
  intro x
  simp [F.radial_deriv, F.circle.1]

theorem XD (f : F.S) : F.X (F.D f) = F.D (F.X f) := by
  apply F.dl_comm
  intro x
  rw [F.radial_deriv, (hasFDerivAt_rotationField _ _ _).fderiv, crossL_apply]
  have h : inner ℝ F.n (rotationField F.o F.n x) = 0 := by
    rw [real_inner_comm, rotationField, inner_cross_self_left]
  rw [h, zero_smul, sub_zero, radial, cross_sub_right', cross_smul_right', cross_self_eq_zero,
    smul_zero, sub_zero]
  rfl

theorem YD (f : F.S) : F.Y (F.D f) = F.D (F.Y f) := by
  apply F.dl_comm
  intro x
  rw [(hasFDerivAt_rotationField _ _ _).fderiv, crossL_apply]
  simp [cross_self_eq_zero]

theorem D_zero {f : F.S} (hf : ∀ x ∈ F.Γ, F.ev x f = 0) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.D f) = 0 := by
  rw [F.D_in (F.sub hx)]
  exact fderiv_rotation_eq_zero_of_vanish F.circle (f := f.val) hf hx (F.diff f (F.sub hx))

end Tube
end QS.CoreFormal
