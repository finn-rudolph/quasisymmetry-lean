module

public import QS.Defs.FlatCollar
import QS.Proofs.JointBoozerActionVector
import QS.Proofs.FlatFrontierCollar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Use the actual marking X to project to the requested level at fixed
angles. Smoothness is local, so no choice of global lifted angles is needed. -/

public section

namespace QS.FlatFrontierLevel

open Set Filter Topology JointBoozer
open scoped ContDiff

/-- The inverse of the scalar primitive, in a neighbourhood of its central value. -/
structure LabelInverse (d : FlatCollar) (a : ℝ) (t : ℝ → ℝ) : Prop where
  width : 0 < a
  zero : t 0 = d.t₀
  smooth : ∀ r : ℝ, |r| < a → ContDiffAt ℝ ∞ t r
  mem : ∀ r : ℝ, |r| < a → t r ∈ d.I
  level : ∀ r : ℝ, |r| < a → ∀ x ∈ d.V, d.Ψ x = r ↔ d.s x = t r

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem exists_labelInverse : ∃ a t, LabelInverse d a t := by
  obtain ⟨p, hp, hd, he⟩ := hv.radial
  have hL := hv.frontier.band.label
  have h₀ := hv.frontier.mem
  have hcenter : p d.t₀ = 0 := by
    have hm := h₀
    rw [← hL.image_eq] at hm
    obtain ⟨x, hx, hxt⟩ := hm
    have hx₀ := hv.centered x ⟨hx, hxt⟩
    rwa [he _ hx, hxt] at hx₀
  have hmono := FlatFrontierCollar.strictMonoOn_of_pos hL.interval_open hL.interval_connected
    hd hv.positive
  have ho : IsOpen (p '' d.I) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have ht := (hp.contDiffAt (hL.interval_open.mem_nhds hz)).hasStrictDerivAt
      (hd z hz) (by simp)
    rw [← ht.map_nhds_eq (hv.positive z hz).ne']
    exact image_mem_map (hL.interval_open.mem_nhds hz)
  let t := Function.invFunOn p d.I
  have hleft : LeftInvOn t p d.I := hmono.injOn.leftInvOn_invFunOn
  have hs : ContDiffOn ℝ ∞ t (p '' d.I) :=
    FlatFrontierCollar.contDiffOn_comp_invFunOn hL.interval_open hL.interval_connected
      hp hd hv.positive (A₀ := id) contDiffOn_id
  obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.mp
    (ho.mem_nhds (show (0 : ℝ) ∈ p '' d.I from ⟨_, h₀, hcenter⟩))
  have hm (r : ℝ) (hr : |r| < a) : r ∈ p '' d.I :=
    hsub (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hr)
  refine ⟨a, t, ha, ?_, fun r hr => hs.contDiffAt (ho.mem_nhds (hm r hr)), ?_, ?_⟩
  · rw [← hcenter]
    exact hleft h₀
  · intro r hr
    obtain ⟨z, hz, rfl⟩ := hm r hr
    rwa [hleft hz]
  · intro r hr x hx
    have ht : d.s x ∈ d.I := hL.image_eq ▸ Set.mem_image_of_mem d.s hx
    obtain ⟨z, hz, rfl⟩ := hm r hr
    rw [he x hx, hleft hz]
    exact hmono.injOn.eq_iff ht hz

/-- Smooth projection to the prescribed flux r, equal to the identity on that level. -/
structure Projection (d : FlatCollar) (a : ℝ) (P : ℝ × E3 → E3) : Prop where
  smooth : ∀ r : ℝ, |r| < a → ∀ x ∈ d.V, ContDiffAt ℝ ∞ P (r, x)
  maps : ∀ r : ℝ, |r| < a → ∀ x ∈ d.V, P (r, x) ∈ d.V
  level : ∀ r : ℝ, |r| < a → ∀ x ∈ d.V, d.Ψ (P (r, x)) = r
  fixes : ∀ r : ℝ, |r| < a → ∀ x ∈ d.V, d.Ψ x = r → P (r, x) = x

theorem exists_projection {a : ℝ} {t : ℝ → ℝ} (ht : LabelInverse d a t) :
    ∃ P, Projection d a P := by
  have hL := hv.frontier.band.label
  have hX := hv.frontier.translation.family
  let A (x : E3) := Function.invFun (d.X (d.s x)) x
  have hs (x) (hx : x ∈ d.V) : d.s x ∈ d.I :=
    hL.image_eq ▸ Set.mem_image_of_mem d.s hx
  have hA (x) (hx : x ∈ d.V) : d.X (d.s x) (A x) = x := by
    apply Function.invFun_eq
    change x ∈ Set.range (d.X (d.s x))
    rw [(hX.chart _ (hs _ hx)).range_eq]
    exact ⟨hx, rfl⟩
  let P (p : ℝ × E3) := d.X (t p.1) (A p.2)
  have hmem (r) (hr : |r| < a) (x) : P (r, x) ∈ leaf d.V d.s (t r) :=
    chart_mem (hX.chart _ (ht.mem r hr)) (A x)
  refine ⟨P, ?_, fun r hr x _ => (hmem r hr x).1, fun r hr x _ =>
    (ht.level r hr _ (hmem r hr x).1).mpr (hmem r hr x).2, ?_⟩
  · intro r hr x hx
    have hF := levelMap_of_family (frameHyp_of_band hv.frontier.band) hL.interval_open hX
    obtain ⟨U, hU, b, -, hb⟩ := hF.exists_local_inverse (q := (d.s x, A x))
      ⟨hs x hx, trivial⟩
    rw [show Function.uncurry d.X (d.s x, A x) = x from hA _ hx] at hU
    have hbs := (hb _ (mem_of_mem_nhds hU)).2.2
    have hb' : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => (t p.1, (b p.2).2)) (r, x) :=
      ((ht.smooth r hr).comp (r, x) contDiffAt_fst).prodMk
        ((hbs.comp (r, x) contDiffAt_snd).snd)
    have hsm := (family_contDiffAt hL.interval_open hX (ht.mem r hr) (b x).2).comp (r, x) hb'
    refine hsm.congr_of_eventuallyEq ?_
    have hrt : ∀ᶠ p : ℝ × E3 in 𝓝 (r, x), |p.1| < a :=
      (continuousAt_fst.abs).eventually (gt_mem_nhds hr)
    filter_upwards [hrt, continuousAt_snd.preimage_mem_nhds hU] with p hp hU'
    obtain ⟨h₁, h₂, -⟩ := hb p.2 hU'
    have hleaf : p.2 ∈ leaf d.V d.s (b p.2).1 := by
      rw [← (hX.chart _ h₂.1).range_eq]
      exact ⟨_, h₁⟩
    apply ((hX.chart _ (ht.mem _ hp)).fibers _ _).mpr
    apply ((hX.chart _ (hs _ hleaf.1)).fibers _ _).mp
    rw [hA _ hleaf.1, hleaf.2]
    exact h₁.symm
  · intro r hr x hx hxc
    change d.X (t r) (A x) = x
    rw [← (ht.level r hr x hx).mp hxc]
    exact hA _ hx

end QS.FlatFrontierLevel
