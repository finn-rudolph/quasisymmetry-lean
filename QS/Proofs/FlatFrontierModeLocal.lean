module

public import QS.Proofs.FlatFrontierDirections
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesRules
import QS.Proofs.FlatFrontierEstimatesModes

/-! A global Fourier error remains an error when it is replaced on each open
component by any function agreeing there, uniformly over all components. -/

public section

namespace QS.FlatCollar

open Set Filter Topology
open scoped ContDiff

variable {d : FlatCollar} {k : ℝ} {a : Modes}

theorem ScalarBound.modes {f : E3 → ℝ} (hv : d.Valid) (hf : d.ScalarBound k f) :
    d.ModeBound k {modesOf (fun y => (f (d.χ y) : ℂ))} := by
  rw [← Set.image_singleton]
  refine d.modes_of_bound _ _ hf ?_
  rintro _ rfl r hr m φ
  have he := d.chart_add_two_pi hv (y := (r,m,φ))
    (d.mem_box_of_strip hv le_rfl ⟨hr,trivial⟩)
  simpa using congrArg (fun x => (f x : ℂ)) he

theorem ModeBound.restrict (ha : d.ModeBound k {a}) {S : Set (Set ℝ × Modes)}
    (he : ∀ p ∈ S, ∀ n : ℤ, n ≠ 0 → ∀ y : ℝ × ℝ, y.1 ∈ p.1 → p.2 n =ᶠ[𝓝 y] a n) :
    d.ModeBoundOn k S := by
  obtain ⟨⟨η,hη,hs⟩,hb⟩ := ha
  refine ⟨⟨η,hη,fun p hp n hn y hy =>
    (hs _ rfl n hn y hy.2).congr_of_eventuallyEq (he _ hp n hn _ hy.1)⟩,?_⟩
  intro b j δ h0 h1 hk
  obtain ⟨C,hC,ε,hε,h⟩ := hb b j δ h0 h1 hk
  refine ⟨C,hC,ε,hε,fun τ hτ p hp n hn y hy i hi => ?_⟩
  rw [((he p hp n hn y hy.1).iteratedFDeriv ℝ i).eq_of_nhds]
  exact h τ hτ _ rfl n hn y hy.2 i hi

end QS.FlatCollar
