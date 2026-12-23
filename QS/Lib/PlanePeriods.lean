module

public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.Fin

/-! # Periods of a map onto a compact set (step A9)

Let `Y` be an open map of a vector space onto a compact set, whose fibres
are cosets of a group `L` of periods. A linear form that vanishes on `L`
descends to the compact image, where it has a maximum. By openness it is
then zero. So `L` spans the space. A discrete subgroup of the plane that
spans it is a lattice, and a linear map takes it to a square lattice.
-/

namespace QS.Analytic

open Set Filter Topology

/-- If the image is compact, the periods span the vector space. -/
public theorem span_periods {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace F] {Y : E → F} {S : Set F}
    (hc : IsCompact S) (hr : range Y = S)
    (ho : ∀ u, ∀ U ∈ 𝓝 u, Y '' U ∈ 𝓝[S] (Y u))
    (L : Submodule ℤ E) (hf : ∀ u v, Y u = Y v → u - v ∈ L) :
    Submodule.span ℝ (L : Set E) = ⊤ := by
  refine top_unique fun w _ =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp ?_
  intro φ hφ
  let g := φ ∘ Function.invFun Y
  have hg (u) : g (Y u) = φ u := by
    refine sub_eq_zero.mp ?_
    unfold g
    rw [Function.comp_apply, ← map_sub]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _
      (Submodule.subset_span (hf _ _ (Function.invFun_eq ⟨u, rfl⟩)))
  have hgc : ContinuousOn g S := by
    intro x hx
    obtain ⟨u, rfl⟩ : x ∈ range Y := hr.symm ▸ hx
    intro U hU
    rw [hg] at hU
    have hu : φ ⁻¹' U ∈ 𝓝 u := φ.continuous_of_finiteDimensional.continuousAt hU
    change g ⁻¹' U ∈ 𝓝[S] (Y u)
    refine mem_of_superset (ho u _ hu) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact show g (Y v) ∈ U from (hg v).symm ▸ (show φ v ∈ U from hv)
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn (hr ▸ range_nonempty Y) hgc
  obtain ⟨u, rfl⟩ : x ∈ range Y := hr.symm ▸ hx
  have hb (v) : φ v ≤ φ u := by
    rw [← hg v, ← hg u]
    exact hmax (hr ▸ mem_range_self v)
  have hp := hb (u + w)
  have hn := hb (u - w)
  rw [map_add] at hp
  rw [map_sub] at hn
  linarith

/-- A discrete subgroup of the plane that spans it is the image of the
square lattice `(τℤ)²` under a linear isomorphism, for any `τ ≠ 0`. -/
public theorem normalize_periods (L : Submodule ℤ (ℝ × ℝ)) [DiscreteTopology L]
    (hs : Submodule.span ℝ (L : Set (ℝ × ℝ)) = ⊤) {τ : ℝ} (hτ : τ ≠ 0) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ v, A v ∈ L ↔
      (∃ m : ℤ, v.1 = m * τ) ∧ (∃ n : ℤ, v.2 = n * τ) := by
  let _ : IsZLattice ℝ L := ⟨hs⟩
  have hr : Module.finrank ℤ L = 2 := by rw [ZLattice.rank ℝ, Module.finrank_prod]; simp
  let b := Module.finBasisOfFinrankEq ℤ L hr
  let e := (b.ofZLatticeBasis ℝ L).equivFun.trans (LinearEquiv.finTwoArrow ℝ ℝ)
  let A := (LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) τ⁻¹ (inv_ne_zero hτ)).trans e.symm
  have he (v) : e (A v) = τ⁻¹ • v := e.apply_symm_apply _
  have hb (z : L) : e z = ((b.equivFun z 0 : ℝ), (b.equivFun z 1 : ℝ)) := by
    simp [e, LinearEquiv.finTwoArrow_apply, Module.Basis.equivFun_apply]
  refine ⟨A.toContinuousLinearEquiv, fun v => ?_⟩
  change A v ∈ L ↔ _
  constructor
  · intro hv
    let z : L := ⟨A v, hv⟩
    have h : v = τ • ((b.equivFun z 0 : ℝ), (b.equivFun z 1 : ℝ)) := by
      rw [← hb]
      change v = τ • e (A v)
      rw [he, smul_inv_smul₀ hτ]
    exact ⟨⟨b.equivFun z 0, by simpa [mul_comm] using congrArg Prod.fst h⟩,
      ⟨b.equivFun z 1, by simpa [mul_comm] using congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    let z := b.equivFun.symm ![m,n]
    have hz : A v = (z : ℝ × ℝ) := by
      apply e.injective
      rw [he, hb, show b.equivFun z = ![m,n] from b.equivFun.apply_symm_apply _]
      ext <;> simp [hm, hn, mul_comm, hτ]
    exact hz.symm ▸ z.property

end QS.Analytic
