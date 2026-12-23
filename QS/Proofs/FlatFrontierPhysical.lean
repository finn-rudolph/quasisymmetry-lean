module

public import QS.Proofs.FlatFrontierStrainRows
import QS.Proofs.FlatFrontierModeLocal
import QS.Proofs.FlatFrontierFixedPulled
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Uniform quadratic estimates for the actual strain residuals. The change of the sources under
the level map is also quadratic. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed Meridian.Fixed
open scoped ContDiff

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {Ω : Zone} (hp : Positive Ω)

include hp

theorem Small.of_ne {s : Strip d ε} {f g : ℤ → s.C} (hf : s.Small Ω 2 f)
    (he : ∀ n : ℤ, n ≠ 0 → g n = f n) : s.Small Ω 2 g := by
  apply s.within hp hf
  intro r n hn y hy
  rw [he n hn]

theorem quad_small {g : Scalar} (hg : Quad d g) : s.Small Ω 2 (s.harmonic hg.smooth) :=
  s.restrict_err hp (Err.of_mode ((hg.bound s.valid).modes s.valid) (by norm_num))
    (fun _ _ _ _ _ => rfl)

theorem pulled_small {g : Scalar} (hg : ContDiffOn ℝ ∞ g d.V)
    (he : d.ScalarBound 2 (fun x => g (G x)-g x)) :
    s.Small Ω 2 (fun n => s.name (pulled_period s.valid hG hg n) -
      s.harmonic (hg.mono (reg_sub s.valid)) n) := by
  apply s.within hp (Err.of_mode (he.modes s.valid) (by norm_num))
  intro r n hn y hy
  have hb := box_of s.valid s.le (Ioo_subset_Icc_self hy)
  have hx : d.base y ∈ FlatFixed.inside d ε := ⟨(y.1,y.2,0),⟨hy,trivial⟩,rfl⟩
  have hr := regular_inside s.valid s.le
  have hg' := hg.mono (show FlatFixed.inside d ε ⊆ d.V from fun _ h =>
    s.valid.sub ((s.valid.regular_slab s.le (inside_sub _ _ h)).1))
  rw [s.read _ (Ioo_subset_Icc_self hy),map_sub]
  change d.fieldMode (g ∘ G) n y - d.fieldMode g n y = d.fieldMode (fun x => g (G x)-g x) n y
  rw [base_coeff s.valid hb,base_coeff s.valid hb,base_coeff s.valid hb,sub_eq_iff_eq_add]
  have h := coeff_add (n := n) (M := 1) hr hx ((pulled_smooth s.valid hG hg).sub hg') hg'
  simpa only [Function.comp_def,sub_add_cancel] using h

theorem sigma_shift : s.Small Ω 2 (fun n => s.sig hG n-s.rawSigma n) :=
  s.pulled_small hG hp s.valid.sigma_smooth hG.sigma

theorem h_shift : s.Small Ω 2 (fun n => s.h0 hG n-s.rawH n) :=
  s.pulled_small hG hp s.valid.source_smooth hG.source

omit hp in
theorem driving (hC : FlatFrontierEstimates) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) :
    s.Driving hG := by
  obtain ⟨hT,hU,hY,hX⟩ := quad_rows s.valid hC hj
  constructor
  · intro Ω hp
    apply ((s.quad_small hp hY).sub hp ((s.sigma_shift hG hp).left hp s.Q)).of_ne hp
    intro n hn
    rw [s.phi1_eq hn hY]
    ring
  · intro Ω hp
    apply ((s.quad_small hp hU).add hp ((s.sigma_shift hG hp).left hp s.omega)).of_ne hp
    intro n hn
    rw [s.phi2_eq hn hU]
    ring
  · intro Ω hp
    exact ((s.quad_small hp hX).sub hp ((s.h_shift hG hp).left hp s.g.δ)).of_ne hp
      (fun _ hn => s.phi3_eq hn hG hX)
  · intro Ω hp
    apply (((s.quad_small hp hT).left hp s.g.c).sub hp
      ((s.sigma_shift hG hp).left hp s.halfF)).of_ne hp
    intro n hn
    rw [s.phi4_eq hn hT]
    ring

end QS.FrontierRows.Strip
