module

public import QS.Proofs.FlatFrontierFixedWord
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Local rules in an open slope component. We use equality of germs, so differentiating in the
radial direction costs no uniform lower bound on the width of a component. -/

public section

namespace QS.FlatFixed

open Set Filter Topology FlatCollar FrontierStrip
open scoped ContDiff

variable {ε L : ℝ} {a b f g : Field} {y : Plane}

theorem local_X (he : f =ᶠ[𝓝 y] g) : chartX f =ᶠ[𝓝 y] chartX g :=
  jet_local [false] he

theorem local_M (he : f =ᶠ[𝓝 y] g) : dm f =ᶠ[𝓝 y] dm g :=
  jet_local [true] he

theorem local_equality {J : Set ℝ} (hJ : IsOpen J) (hy : y.1 ∈ J)
    (h : ∀ z : Plane, z.1 ∈ J → f z = g z) : f =ᶠ[𝓝 y] g := by
  filter_upwards [continuousAt_fst.preimage_mem_nhds (hJ.mem_nhds hy)] with z hz
  exact h z hz

namespace Direction

variable {D : Field → Field} {v : Plane} (hd : Direction D v)
include hd

theorem mul_local (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g) (hy : y.1 ∈ Ioo 0 ε) :
    D (f*g) =ᶠ[𝓝 y] f * D g + D f * g := by
  apply local_equality isOpen_Ioo hy
  intro z hz
  have h₁ := (hf.smooth _ (Ioo_subset_Icc_self hz)).differentiableAt (by simp)
  have h₂ := (hg.smooth _ (Ioo_subset_Icc_self hz)).differentiableAt (by simp)
  rw [hd.value (h₁.mul h₂),Pi.add_apply,Pi.mul_apply,Pi.mul_apply,hd.value h₁,hd.value h₂,
    fderiv_mul h₁ h₂]
  simp [mul_comm]

theorem add_local (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g) (hy : y.1 ∈ Ioo 0 ε) :
    D (f+g) =ᶠ[𝓝 y] D f + D g := by
  apply local_equality isOpen_Ioo hy
  intro z hz
  have h₁ := (hf.smooth _ (Ioo_subset_Icc_self hz)).differentiableAt (by simp)
  have h₂ := (hg.smooth _ (Ioo_subset_Icc_self hz)).differentiableAt (by simp)
  rw [hd.value (h₁.add h₂),Pi.add_apply,hd.value h₁,hd.value h₂,fderiv_add h₁ h₂]
  rfl

theorem comm_local {D' : Field → Field} {w : Plane} (hd' : Direction D' w)
    (hf : SmoothPeriod ε L f) (hy : y.1 ∈ Ioo 0 ε) : D (D' f) =ᶠ[𝓝 y] D' (D f) :=
  local_equality isOpen_Ioo hy fun z hz => hd.comm_at hd' (hf.smooth z (Ioo_subset_Icc_self hz))

end Direction

theorem jet_add_local (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g)
    (hy : y.1 ∈ Ioo 0 ε) (w : List Bool) :
    jet w (f+g) =ᶠ[𝓝 y] jet w f + jet w g := by
  have hε := hy.1.trans hy.2
  induction w generalizing f g with
  | nil => exact EventuallyEq.rfl
  | cons b w ih =>
    cases b
    · exact (jet_local w (xd.add_local hf hg hy)).trans
        (ih (xd.regular hε hf) (xd.regular hε hg))
    · exact (jet_local w (md.add_local hf hg hy)).trans
        (ih (md.regular hε hf) (md.regular hε hg))

end QS.FlatFixed
