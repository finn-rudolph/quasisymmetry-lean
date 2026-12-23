module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Immersions into a regular level (step A8)

A map of a space `P` into a level of a function `s`, with injective
derivative and `dim P + 1` equal to the ambient dimension, is locally
injective and open onto the level. Project to `P` by a left inverse of the
derivative. Together with `s` this gives local coordinates of the ambient
space.
-/

namespace QS.Analytic

open Set Filter Topology

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem local_inverse {f : E → P} {D : E →L[ℝ] P} {x : E}
    (hd : HasStrictFDerivAt f D x) (h : Function.Surjective D)
    (hn : Module.finrank ℝ E = Module.finrank ℝ P) :
    ∃ U ∈ 𝓝 x, InjOn f U := by
  let e := (LinearEquiv.ofBijective D.toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hn).mpr h, h⟩).toContinuousLinearEquiv
  have he : HasStrictFDerivAt f (e : E →L[ℝ] P) x := hd
  let Φ := he.toOpenPartialHomeomorph f
  exact ⟨Φ.source, Φ.open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source, Φ.injOn⟩

/-- An immersion of the right dimension into a regular level is locally
injective and maps neighbourhoods to relative neighbourhoods. -/
public theorem level_immersion {Y : P → E} {s : E → ℝ} {S : Set E} {t : ℝ} {u : P}
    {A : P →L[ℝ] E} {D : E →L[ℝ] ℝ}
    (hY : HasStrictFDerivAt Y A u) (hs : HasStrictFDerivAt s D (Y u))
    (hi : Function.Injective A) (hr : Function.Surjective D) (ht : ∀ v, D (A v) = 0)
    (hn : Module.finrank ℝ E = Module.finrank ℝ (ℝ × P))
    (hl : ∀ v, s (Y v) = t) (hS : ∀ y ∈ S, s y = t) :
    (∃ U ∈ 𝓝 u, InjOn Y U) ∧ ∀ U ∈ 𝓝 u, Y '' U ∈ 𝓝[S] (Y u) := by
  obtain ⟨p, hp⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let π := p.toContinuousLinearMap
  have hπ (v) : π (A v) = v := LinearMap.congr_fun hp v
  have hd := (π.hasStrictFDerivAt).comp u hY
  have hu : Function.Surjective (π.comp A) := fun v => ⟨v, hπ v⟩
  constructor
  · obtain ⟨U, hU, h⟩ := local_inverse hd hu rfl
    exact ⟨U, hU, fun _ ha _ hb e => h ha hb (congrArg π e)⟩
  have hb : Function.Surjective (D.prod π) := by
    rintro ⟨r, v⟩
    obtain ⟨z, hz⟩ := hr r
    exact ⟨z + A (v - π z), by simp [hz, ht, hπ]⟩
  obtain ⟨W, hW, hinj⟩ := local_inverse (hs.prodMk π.hasStrictFDerivAt) hb hn
  intro U hU
  have hpU : (π ∘ Y) '' (U ∩ Y ⁻¹' W) ∈ 𝓝 (π (Y u)) := by
    rw [← hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hu)]
    exact image_mem_map (inter_mem hU (hY.continuousAt hW))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (π.continuous.continuousAt.preimage_mem_nhds hpU),
    mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with y hy hyW hyS
  obtain ⟨v, ⟨hv, hvW⟩, he⟩ := hy
  exact ⟨v, hv, hinj hvW hyW (Prod.ext ((hl v).trans (hS _ hyS).symm) he)⟩

end QS.Analytic
