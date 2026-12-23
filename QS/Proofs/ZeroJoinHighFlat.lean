module

public import QS.Proofs.ZeroJoinHighReal
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Passage of the actual MHD force to mixed jets of the reference.
Here we first transfer identities of all ambient derivatives through
contractions and through differentiation. -/

@[expose] public section

namespace QS.Meridian.High.Point

open Set
open scoped ContDiff
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {b : Point 0}

structure Flat (b : Point 0) (v : E3 → E) : Prop where
  smooth : ContDiffOn ℝ ∞ v b.U
  zero : ∀ n, iteratedFDeriv ℝ n v b.z = 0

namespace Flat
variable {u : E3 → E} {v : E3 → F}

theorem within (hu : b.Flat u) (n) : iteratedFDerivWithin ℝ n u b.U b.z = 0 :=
  (iteratedFDerivWithin_of_isOpen n b.reg.isOpen b.inside).trans (hu.zero n)

theorem df (hu : b.Flat u) : b.Flat (fderiv ℝ u) := by
  refine ⟨hu.smooth.fderiv_of_isOpen b.reg.isOpen (by simp),fun n => norm_eq_zero.mp ?_⟩
  rw [norm_iteratedFDeriv_fderiv,hu.zero,norm_zero]

theorem clm {w : E3 → E →L[ℝ] F} (hw : ContDiffOn ℝ ∞ w b.U)
    (hu : ContDiffOn ℝ ∞ u b.U) (hf : b.Flat w ∨ b.Flat u) :
    b.Flat (fun y => w y (u y)) := by
  refine ⟨hw.clm_apply hu, fun n => norm_le_zero_iff.mp ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen n b.reg.isOpen b.inside]
  refine (norm_iteratedFDerivWithin_clm_apply hw hu b.reg.isOpen.uniqueDiffOn b.inside
    (by simp : (n : WithTop ℕ∞) ≤ ∞)).trans ?_
  rcases hf with h | h <;> simp [h.within]

theorem apply {w : E3 → E3} (hu : b.Flat u) (hw : ContDiffOn ℝ ∞ w b.U) :
    b.Flat (fun y => fderiv ℝ u y (w y)) :=
  clm hu.df.smooth hw (.inl hu.df)

theorem innerL {u v : E3 → E3} (hu : b.Flat u) (hv : ContDiffOn ℝ ∞ v b.U) :
    b.Flat (fun y => inner ℝ (u y) (v y)) := by
  refine ⟨hu.smooth.inner ℝ hv,fun n => norm_le_zero_iff.mp ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen n b.reg.isOpen b.inside]
  refine ((innerSL ℝ (E := E3)).norm_iteratedFDerivWithin_le_of_bilinear hu.smooth hv
    b.reg.isOpen.uniqueDiffOn b.inside (by simp : (n : WithTop ℕ∞) ≤ ∞)).trans ?_
  simp [hu.within]

theorem mixed {u : E3 → ℝ} (hu : b.Flat u) (w : List Bool) : jet b.f w u b.z = 0 := by
  induction w generalizing u with
  | nil =>
    have h := congrArg (fun l => l 0) (hu.zero 0)
    change u b.z = 0
    simpa only [iteratedFDeriv_zero_apply,zero_apply] using h
  | cons i w ih => exact ih (hu.apply (b.smooth i))

theorem proj {u : E3 → ℝ} (hu : b.Flat u) : b.ofFun hu.smooth = 0 :=
  (b.mk_zero _).mpr hu.mixed

end Flat

variable (b)

theorem smooth_B : ContDiffOn ℝ ∞ b.join.B b.U :=
  b.join.setting.band.equilibrium.field_smooth.mono b.join.adapted.subset

theorem flat : b.Flat (b.join.B-b.f.star) := by
  refine ⟨b.smooth_B.sub b.reg.smooth_star,fun n => ?_⟩
  have h := b.reg.isOpen.mem_nhds b.inside
  rw [iteratedFDeriv_sub_apply ((b.smooth_B.contDiffAt h).of_le (by simp))
    ((b.reg.smooth_star.contDiffAt h).of_le (by simp)), (b.join.jets _ b.mem n).2,sub_self]

def form (v w u : E3 → E3) (x : E3) := inner ℝ (fderiv ℝ v x (w x)) (u x)

def trilinear {v w u : E3 → E3} (hv : ContDiffOn ℝ ∞ v b.U) (hw : ContDiffOn ℝ ∞ w b.U)
    (hu : ContDiffOn ℝ ∞ u b.U) : b.Q :=
  b.ofFun (((hv.fderiv_of_isOpen b.reg.isOpen (by simp)).clm_apply hw).inner ℝ hu)

theorem tri {v w u : E3 → E3} (hv : ContDiffOn ℝ ∞ v b.U) (hw : ContDiffOn ℝ ∞ w b.U)
    (hu : ContDiffOn ℝ ∞ u b.U) : b.Rel (b.trilinear hv hw hu) (form v w u) :=
  ⟨((hv.fderiv_of_isOpen b.reg.isOpen (by simp)).clm_apply hw).inner ℝ hu,rfl⟩

theorem change₁ {w u : E3 → E3} (hw : ContDiffOn ℝ ∞ w b.U) (hu : ContDiffOn ℝ ∞ u b.U) :
    b.trilinear b.smooth_B hw hu = b.trilinear b.reg.smooth_star hw hu := by
  have hh := (b.flat.apply hw).innerL hu
  rw [← sub_eq_zero,← hh.proj]
  refine ((b.tri b.smooth_B hw hu).sub (b.tri b.reg.smooth_star hw hu)).same (b.rel hh.smooth) ?_
  intro x hx
  simp only [Pi.sub_apply,form,fderiv_sub (b.reg.diff b.smooth_B hx)
    (b.reg.diff b.reg.smooth_star hx),sub_apply,inner_sub_left]

theorem change₂ {v u : E3 → E3} (hv : ContDiffOn ℝ ∞ v b.U) (hu : ContDiffOn ℝ ∞ u b.U) :
    b.trilinear hv b.smooth_B hu = b.trilinear hv b.reg.smooth_star hu := by
  have hh := (Flat.clm (hv.fderiv_of_isOpen b.reg.isOpen (by simp)) b.flat.smooth
    (.inr b.flat)).innerL hu
  rw [← sub_eq_zero,← hh.proj]
  refine ((b.tri hv b.smooth_B hu).sub (b.tri hv b.reg.smooth_star hu)).same (b.rel hh.smooth) ?_
  intro x _
  simp only [Pi.sub_apply,form,map_sub,inner_sub_left]

theorem change₃ {v w : E3 → E3} (hv : ContDiffOn ℝ ∞ v b.U) (hw : ContDiffOn ℝ ∞ w b.U) :
    b.trilinear hv hw b.smooth_B = b.trilinear hv hw b.reg.smooth_star := by
  have hh := b.flat.innerL ((hv.fderiv_of_isOpen b.reg.isOpen (by simp)).clm_apply hw)
  rw [← sub_eq_zero,← hh.proj]
  refine ((b.tri hv hw b.smooth_B).sub (b.tri hv hw b.reg.smooth_star)).same (b.rel hh.smooth) ?_
  intro x _
  simp only [Pi.sub_apply,form]
  rw [real_inner_comm _ (b.join.B x - _),inner_sub_right]

end
end QS.Meridian.High.Point
