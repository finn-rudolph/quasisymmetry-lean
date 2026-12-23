module

public import QS.Lib.ParticularConicRates
public import QS.Statements.ParticularPlaces
import QS.Lib.ParticularConicTaylor
import QS.Lib.ParticularConicInvariants
import QS.Lib.PressureRowModelVars
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Pointwise consequences at **each** center of an analytic moving subarc
where the curvature derivative is nonzero. -/

public section

namespace QS.ParticularConic

open PressureRowModel Filter Topology
open scoped LaurentSeries ContDiff

variable {d : PressureData} {U : Set ℝ} {s : ℝ}

private theorem kJet (h : d.RegularOn U) (hs : s ∈ U) :
    D (jet s d.k) = (jet s d.pD - jet s d.x) * jet s d.k := by
  have hh := h.isOpen.mem_nhds hs
  have hk := h.curvature.contDiffAt hh
  have hp := (contDiffOn_pD h).contDiffAt hh
  have hx := (contDiffOn_x h).contDiffAt hh
  have ho : deriv d.k =ᶠ[𝓝 s] fun u => (d.pD u - d.x u) * d.k u := by
    filter_upwards [hh] with u hu
    rw [deriv_k_eq h hu, mul_comm]
  rw [jet_deriv, jet_congr ho, jet_mul (f := fun u => d.pD u - d.x u) (hp.sub hx) hk, jet_sub hp hx]

private theorem xJet (h : d.RegularOn U) (hR : d.RatesOn U) (hs : s ∈ U) :
    D (jet s d.x) = jet s d.x ^ 2 + (algebraMap ℝ ℂ⸨X⸩ d.profiles.n) ^ 2 *
      (1 - ((jet s d.k ^ 2) ^ 2)⁻¹) + 2 * algebraMap ℝ ℂ⸨X⸩ d.profiles.n * jet s d.Yc /
        jet s d.k ^ 2 := by
  have hh := h.isOpen.mem_nhds hs
  have hk := h.curvature.contDiffAt hh
  have hy := (contDiffOn_Yc h).contDiffAt hh
  have hx := (contDiffOn_x h).contDiffAt hh
  have h0 := k_ne h hs
  have ho : deriv d.x =ᶠ[𝓝 s] fun u =>
      d.x u ^ 2 + d.profiles.n ^ 2 * (1 - ((d.k u ^ 2) ^ 2)⁻¹) +
        2 * d.profiles.n * d.Yc u / d.k u ^ 2 := by
    filter_upwards [hh] with u hu
    exact (hR u hu).2
  rw [jet_deriv, jet_congr ho]
  simp (disch := solve | simp [h0] | fun_prop (disch := simp [h0])) only
    [jet_add, jet_sub, jet_mul, jet_pow, jet_div, jet_inv, jet_const, map_one, map_ofNat]

private theorem shiftJet {k x : ℝ → ℝ} (hk : ContDiffAt ℝ ∞ k s) (h0 : k s ≠ 0)
    (hx : ContDiffAt ℝ ∞ x s) (n : ℝ) :
    jet s (fun u => shift (k u) (x u) n) =
      shift (jet s k) (jet s x) (algebraMap ℝ ℂ⸨X⸩ n) := by
  unfold shift energy
  simp (disch := solve | simp [h0] | fun_prop (disch := simp [h0])) only
    [jet_add, jet_sub, jet_mul, jet_pow, jet_div, jet_const, map_ofNat]

/-- No common choice of a complex sign is used at different places. -/
theorem atCenter (h21 : ParticularPlaces) (hc : IsPreconnected U) (h : d.RegularOn U)
    (hm : d.MovesOn U) (hp : d.ParticularThrough U 3) (h5 : Pressure.P5 d U)
    (ha : d.AnalyticOn U) (hs : s ∈ U) (halg : d.LowerAlgebraicAt s)
    (hd : deriv d.k s ≠ 0) :
    d.pD s = (ratio d.profiles : ℝ) * d.x s ∧
    d.profiles.n * d.Yc s = -(ratio d.profiles : ℝ) * shift (d.k s) (d.x s) d.profiles.n := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  have hk : d.coord s 0 ≠ 0 := by
    apply (map_ne_zero (d.germField s).val).mp
    rw [k_val]
    exact jet_ne (k_ne h hs)
  have curve := curveOfLower halg (by rw [k_val, jet_deriv]; exact jet_ne hd)
  have bounds := boundsOfPlaces h21 hc h hm hp h5 ha hs halg hk
  have H := germRelations curve bounds (ratio_cases d.profiles)
  simp only [k_val, x_val, y_val, p_val, n_val] at H
  obtain ⟨h1, h2⟩ := H ((map_ne_zero _).mpr h.transverse) (constants.deriv.const _)
    (kJet h hs) (xJet h (ratesOn_of_riccatiOn h h5.1.1) hs) jet_real
  have hh := h.isOpen.mem_nhds hs
  have he := shiftJet (h.curvature.contDiffAt hh) (k_ne h hs) ((contDiffOn_x h).contDiffAt hh)
    d.profiles.n
  have hb : (ratio d.profiles : ℂ⸨X⸩) = algebraMap ℝ ℂ⸨X⸩ (ratio d.profiles : ℝ) :=
    (map_ratCast _ _).symm
  rw [hb, ← jet_const_mul] at h1
  rw [hb, ← he, ← map_neg, ← jet_const_mul, ← jet_const_mul] at h2
  exact ⟨jet_value h1, jet_value h2⟩

end QS.ParticularConic
