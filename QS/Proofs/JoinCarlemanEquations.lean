module

public import QS.Proofs.JoinCarlemanTrack
public import QS.Proofs.NonzeroJoinNormal
import QS.Proofs.ZeroMomentBracketCross
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.LinearCombination
/-! Jet inequalities for the normalized variation system. The coefficient G is an arbitrary smooth
covector, represented by a vector. We take the transport direction L = B × G without
normalizing it. -/

@[expose] public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff

open Asymptotics NonzeroJoin

def proj (U G : Field) (x : E3) := inner ℝ (U x) (G x)

def binormal (B G : Field) (x : E3) := cross (B x) (G x)

/-- Data needed for the algebraic reduction. No label or phase occurs. -/
structure System (W : Set E3) (B U G : Field) where
  ℓ₀ : E3 → E3 →L[ℝ] ℝ
  ℓ₁ : E3 → E3 →L[ℝ] ℝ
  M₀ : E3 → E3 →L[ℝ] E3
  M₁ : E3 → E3 →L[ℝ] E3
  op : IsOpen W
  hB : ContDiffOn ℝ ∞ B W
  hU : ContDiffOn ℝ ∞ U W
  hG : ContDiffOn ℝ ∞ G W
  h₀ : ContDiffOn ℝ ∞ ℓ₀ W
  h₁ : ContDiffOn ℝ ∞ ℓ₁ W
  k₀ : ContDiffOn ℝ ∞ M₀ W
  k₁ : ContDiffOn ℝ ∞ M₁ W
  perp : ∀ x ∈ W, inner ℝ (U x) (B x) = 0
  div : ∀ x ∈ W, divergence U x = ℓ₁ x (along B U x) + ℓ₀ x (U x)
  second : ∀ x ∈ W, along B (along B U) x =
    -gradient (proj U G) x + M₁ x (along B U x) + M₀ x (U x)

variable {W : Set E3} {o : E3} {B U G X : Field} {m : Scalar}

private theorem track_cross (h : Track W o X m U) (hG : ContDiffOn ℝ ∞ G W) :
    Track W o X m (fun x => cross (G x) (U x)) := by
  have a := h.app (ZeroMoment.crossBilin.contDiff.comp_contDiffOn hG)
  exact a.congr fun x _ => ZeroMoment.crossBilin_apply _ _

private theorem full_transpose (h : Full W o m U) (hG : ContDiffOn ℝ ∞ G W) :
    Full W o m (fun x => transposeE (fderiv ℝ G x) (U x)) :=
  h.app (contDiffOn_transposeE (hG.fderiv_of_isOpen (h 0).op (by simp)))

/-- A trace identity eliminates the binormal derivative of the entire vector.
It uses the two scalar products rather than a moving orthonormal frame. -/
theorem System.binormal_eq (S : System W B U G) {x : E3} (hx : x ∈ W) :
    along (binormal B G) U x =
      divergence U x • binormal B G x -
        cross (B x) (gradient (proj U G) x - transposeE (fderiv ℝ G x) (U x)) -
        cross (G x) (transposeE (fderiv ℝ B x) (U x)) := by
  have h := ZeroMoment.inner_cross_trace (fderiv ℝ U x) (B x) (G x)
  have hu := diff S.op S.hU hx
  have hg := diff S.op S.hG hx
  have hb := diff S.op S.hB hx
  have hp := inner_deriv_perp hb hu (eventually_of_mem (S.op.mem_nhds hx) S.perp)
  apply ext_inner_right ℝ
  intro v
  specialize h v
  rw [ZeroMoment.trace_eq_divergence] at h
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, ZeroMoment.inner_cross_cycle,
    ZeroMoment.inner_cross_cycle (G x), inner_sub_left, inner_transposeE, inner_transposeE,
    ← fderiv_eq_inner_gradient]
  unfold proj
  rw [fderiv_inner_apply ℝ hu hg]
  unfold along binormal
  rw [cross_swap v (G x), map_neg, inner_neg_right]
  specialize hp (cross (G x) v)
  rw [← real_inner_comm (B x) (fderiv ℝ U x (cross (G x) v))] at h
  linarith only [h, hp]

theorem System.transport_full (S : System W B U G) (h : Full W o m U)
    (k : Full W o m (along B U)) (u : Full W o m (gradient (proj U G))) :
    Full W o m (along (binormal B G) U) := by
  have d : Full W o m (divergence U) :=
    ((k.app S.h₁).add (h.app S.h₀)).congr fun x hx => (S.div x hx).symm
  intro i
  have a := (d i).times (show ContDiffOn ℝ ∞ (binormal B G) W from contDiffOn_cross S.hB S.hG)
  have b := track_cross ((u i).sub (full_transpose h S.hG i)) S.hB
  have c := track_cross (full_transpose h S.hB i) S.hG
  exact ((a.sub b).sub c).congr fun _ hx => (S.binormal_eq hx).symm

private theorem System.proj_along (S : System W B U G) (h : Full W o m U)
    (k : Full W o m (along B U)) : Full W o m (along B (proj U G)) := by
  have a := k.app (contDiffOn_innerL S.hG)
  have b := h.app (contDiffOn_innerL (smooth_along S.op S.hB S.hG))
  apply (a.add b).congr
  intro x hx
  unfold along proj
  simp only [innerL_apply, fderiv_inner_apply ℝ (diff S.op S.hU hx) (diff S.op S.hG hx)]
  rw [← real_inner_comm (G x) (fderiv ℝ U x (B x)),
    ← real_inner_comm (fderiv ℝ G x (B x)) (U x), add_comm]

theorem System.proj_smooth (S : System W B U G) : ContDiffOn ℝ ∞ (proj U G) W :=
  S.hU.inner ℝ S.hG

/-- Only one magnetic derivative of ∇u is needed to estimate Δu. -/
private theorem System.grad_line (S : System W B U G) (h : Full W o m U)
    (k : Full W o m (along B U)) : Track W o B m (gradient (proj U G)) := by
  have a : Full W o m (proj U G) := by
    apply (h.app (contDiffOn_innerL S.hG)).congr
    intro x _
    exact real_inner_comm (U x) (G x)
  exact track_gradient (track_col a S.hB (S.proj_along h k))

private theorem System.second_line (S : System W B U G) (h : Full W o m U)
    (k : Full W o m (along B U)) : Track W o B m (along B (along B U)) := by
  have a := ((k.app S.k₁).add (h.app S.k₀)).track S.hB
  apply (a.sub (S.grad_line h k)).congr
  intro x hx
  rw [S.second x hx]
  abel

private theorem System.div_line (S : System W B U G) (h : Full W o m U)
    (k : Full W o m (along B U)) : Track W o B m (divergence (along B U)) := by
  have a := (k.track S.hB).along_app' S.h₁ S.hB (S.second_line h k)
  have b := (h.track S.hB).along_app' S.h₀ S.hB (k.track S.hB)
  have c := track_comm (track_col h S.hB k) S.hB
  apply ((a.add b).add c).congr
  intro x hx
  have he : divergence U =ᶠ[𝓝 x] fun y => S.ℓ₁ y (along B U y) + S.ℓ₀ y (U y) :=
    eventually_of_mem (S.op.mem_nhds hx) S.div
  rw [div_along S.op S.hU S.hB hx]
  congr 1
  have ha : DifferentiableAt ℝ (fun y => S.ℓ₁ y (along B U y)) x :=
    diff S.op (S.h₁.clm_apply (k 0).sm) hx
  have hb : DifferentiableAt ℝ (fun y => S.ℓ₀ y (U y)) x :=
    diff S.op (S.h₀.clm_apply S.hU) hx
  rw [← along_add ha hb]
  unfold along
  rw [he.fderiv_eq]
  rfl

/-- The bound on the Laplacian of `proj U G` before taking squares. -/
theorem System.lap_bound (S : System W B U G) (h : Full W o m U)
    (k : Full W o m (along B U)) : lap (proj U G) =O[𝓝 o] m := by
  have a := (k.app S.k₁).add (h.app S.k₀)
  have b := (S.div_line h k).der.add (k.comm_bound S.hB)
  refine (a.div.sub b).congr' ?_ .rfl
  filter_upwards [S.op.mem_nhds (h 0).mem] with x hx
  let Y : Field := fun y => S.M₁ y (along B U y) + S.M₀ y (U y)
  have he : gradient (proj U G) =ᶠ[𝓝 x] fun y => Y y + (-1 : ℝ) • along B (along B U) y := by
    filter_upwards [S.op.mem_nhds hx] with y hy
    rw [S.second _ hy]
    unfold Y
    simp only [neg_smul, one_smul]
    abel
  have hd : DifferentiableAt ℝ (along B (along B U)) x :=
    diff S.op (smooth_along S.op S.hB (k 0).sm) hx
  have hY : DifferentiableAt ℝ Y x := diff S.op (a 0).sm hx
  have hn : DifferentiableAt ℝ (fun y => (-1 : ℝ) • along B (along B U) y) x :=
    (differentiableAt_const (-1 : ℝ)).smul hd
  rw [lap, divergence_congr he, divergence_add hY hn, divergence_smul (differentiableAt_const _) hd,
    div_along S.op (k 0).sm S.hB hx, fderiv_const_apply, zero_apply]
  simp [Y, sub_eq_add_neg]

/-- Commuting B² through a spatial column costs one derivative of Z or U. -/
theorem System.second_col (S : System W B U G) (h : Full W o m U)
    (k : Full W o m (along B U)) (u : Full W o m (gradient (proj U G))) (i : Fin 3) :
    along B (along B (col U i)) =O[𝓝 o] m := by
  have v : Full W o m (along B (along B U)) := by
    apply (((k.app S.k₁).add (h.app S.k₀)).sub u).congr
    intro x hx
    rw [S.second x hx]
    abel
  have a := track_col k S.hB v i
  have b := track_along (track_col h S.hB k) (smooth_col S.op S.hB i)
  have c : Track W o B m (along B (col U i)) :=
    (a.sub b).congr fun _ hx => sub_eq_of_eq_add (col_along S.op S.hU S.hB hx i)
  exact c.der

end QS.JoinCarleman
