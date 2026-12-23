module

public import QS.Proofs.FlatFrontierParam
public import QS.Statements.FlatFrontierEstimates
import QS.Proofs.FlatFrontierOrbit
import QS.Proofs.FlatFrontierEstimates
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! First bound the displacement on the true orbit of the section in norm.
A uniform interpolation estimate supplies all orders of the displacement. -/

public section

namespace QS.FlatFrontierLevel

open Set Real FlatCollar
open scoped NNReal ContDiff

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem psi_small {a : ℝ} (ha : 0 < a) :
    ∃ b > 0, b ≤ d.ε ∧ ∀ x ∈ d.slab b, |d.Ψ x| < a := by
  let W := d.V ∩ (fun x => |d.Ψ x|) ⁻¹' Iio a
  have ho : IsOpen W := hv.primitive.smooth.continuousOn.abs.isOpen_inter_preimage
    hv.frontier.band.label.isOpen isOpen_Iio
  have hW : d.slab 0 ⊆ W := by
    rw [hv.central]
    intro x hx
    refine ⟨hx.1, ?_⟩
    change |d.Ψ x| < a
    rwa [hv.centered x hx, abs_zero]
  obtain ⟨b, hb, hle, hsub⟩ := slab_small hv ho hW
  exact ⟨b, hb, hle, fun x hx => (hsub hx).2⟩

theorem psi_close (hs : d.ScalarBound 1 (d.Ψ - d.mean))
    {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ η ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 η, ∀ r ∈ Icc 0 τ, ∀ m : ℝ,
      |d.Ψ (d.χ (r, m, 0)) - r| ≤ C * d.F τ ^ b := by
  obtain ⟨C, hC, η, hη, h⟩ := hs.2 0 (1 - b) (by linarith) (by linarith) (by linarith)
  refine ⟨C, hC, η, hη, fun τ hτ r hr m => ?_⟩
  have hbox : (r, m, (0 : ℝ)) ∈ d.box :=
    ⟨⟨(neg_nonpos.mpr hv.width.le).trans hr.1, hr.2.trans (hτ.2.trans hη.2)⟩, trivial⟩
  have h0 := h τ hτ _ (mem_singleton _) (r, m, 0) ⟨hr, trivial⟩ 0 le_rfl
  rw [norm_iteratedFDeriv_zero, sub_sub_cancel] at h0
  simpa only [Pi.sub_apply, Complex.norm_real, Real.norm_eq_abs,
    (hv.chart _ hbox).2.2.2.1] using h0

namespace Param

variable {a : ℝ} {P : ℝ × E3 → E3} {G : E3 → E3} (h : Param d a P G)
include h

theorem radial_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ d.slab d.ε, |d.Ψ x| ≤ a / 2 →
    ∀ r ∈ Icc 0 (a / 2), ∀ φ ∈ Icc 0 (2 * π),
      dist (d.Φ φ (P (r, x))) (d.Φ φ x) ≤ L * |d.Ψ x - r| := by
  let K := Icc 0 (2 * π) ×ˢ (Icc (-(a/2)) (a/2) ×ˢ d.slab d.ε)
  have hc : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (compact_slab hv hv.width.le le_rfl))
  let f (z : ℝ × ℝ × E3) := d.Φ z.1 (P z.2)
  have hlt : a/2 < a := half_lt_self h.width
  have hs : ∀ z ∈ K, ContDiffAt ℝ ∞ f z := by
    rintro ⟨φ, r, x⟩ ⟨-, hr, hx⟩
    have hr' : |r| < a := (abs_le.mpr hr).trans_lt hlt
    have hx' : x ∈ d.V := slab_sub hv le_rfl hx
    have hP := (h.proj.smooth r hr' x hx').comp (φ, r, x) contDiffAt_snd
    have hΦ := hv.frontier.translation.action.smooth.contDiffAt
      ((isOpen_univ.prod hv.frontier.band.label.isOpen).mem_nhds
        (show (φ, P (r, x)) ∈ univ ×ˢ d.V from ⟨trivial, h.proj.maps r hr' x hx'⟩))
    exact hΦ.comp (φ, r, x) (contDiffAt_fst.prodMk hP)
  obtain ⟨L, hL⟩ := compact_lipschitz hc hs
  refine ⟨L, L.2, fun x hx hx' r hr φ hφ => ?_⟩
  have hr' : |r| ≤ a/2 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have hd := hL.dist_le_mul _ (show (φ, r, x) ∈ K from ⟨hφ, abs_le.mp hr', hx⟩)
    _ (show (φ, d.Ψ x, x) ∈ K from ⟨hφ, abs_le.mp hx', hx⟩)
  simp only [f, h.proj.fixes _ (hx'.trans_lt hlt) x (slab_sub hv le_rfl hx) rfl,
    Prod.dist_eq, dist_self] at hd
  rw [max_eq_left dist_nonneg, max_eq_right dist_nonneg, Real.dist_eq, abs_sub_comm r] at hd
  exact hd

theorem near_zero (hs : d.ScalarBound 1 (d.Ψ - d.mean)) (b : ℝ) (hb : 0 < b) (hb' : b < 1) :
    ∃ C : ℝ, ∃ η > 0, ∀ τ ∈ Ioc 0 η, ∀ y ∈ strip τ,
      dist (G (d.χ y)) (d.χ y) ≤ C * d.F τ ^ b := by
  obtain ⟨c, hc, hcε, hψ⟩ := psi_small hv (half_pos h.width)
  obtain ⟨L, hL, hrad⟩ := h.radial_lipschitz hv
  obtain ⟨C, hC, horb⟩ := orbit_close hv
  obtain ⟨D, -, δ, hδ, hD⟩ := psi_close hv hs hb hb'
  obtain ⟨s, hs', hF⟩ := d.F_small hv 1 one_pos
  refine ⟨L * D + C, min (min c (a / 2)) (min δ s),
    lt_min (lt_min hc (half_pos h.width)) (lt_min hδ.1 hs'.1), ?_⟩
  rintro τ hτ ⟨r, m, φ⟩ ⟨hr, -⟩
  change r ∈ Icc 0 τ at hr
  have ht := le_min_iff.mp hτ.2
  obtain ⟨htc, hta⟩ := le_min_iff.mp ht.1
  obtain ⟨htδ, hts⟩ := le_min_iff.mp ht.2
  have htε : τ ≤ d.ε := htc.trans hcε
  have hr' : r ∈ Icc (-d.ε) d.ε :=
    ⟨(neg_nonpos.mpr hv.width.le).trans hr.1, hr.2.trans htε⟩
  have hp : Function.Periodic (fun b => d.χ (r, m, b)) (2 * π) := by
    intro z
    simpa using d.chart_add_two_pi hv (y := (r, m, z)) ⟨hr', trivial⟩
  obtain ⟨θ, hθ', he⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos φ
  have hθ : θ ∈ Icc 0 (2 * π) := ⟨hθ'.1, hθ'.2.le⟩
  let x := d.χ (r, m, 0)
  have hx : ∀ u, τ ≤ u → x ∈ d.slab u := fun u hu =>
    ⟨(r, m, 0), ⟨⟨hr.1, hr.2.trans hu⟩, trivial⟩, rfl⟩
  have hF0 := d.F_nonneg_of_valid hv τ ⟨hτ.1, htε⟩
  have hpow : d.F τ ≤ d.F τ ^ b := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hF0 (hF τ ⟨hτ.1, hts⟩) hb.le hb'.le
  have hu : (r, m, θ) ∈ region a :=
    strip_region (hta.trans_lt (half_lt_self h.width)) ⟨hr, trivial⟩
  rw [he, h.formula _ hu, hv.rotation r hr' m θ]
  refine (dist_triangle _ (d.Φ θ x) _).trans ?_
  rw [add_mul, mul_assoc]
  exact add_le_add
    ((hrad x (hx _ htε) (hψ x (hx _ htc)).le r ⟨hr.1, hr.2.trans hta⟩ θ hθ).trans
      (mul_le_mul_of_nonneg_left (hD τ ⟨hτ.1, htδ⟩ r hr m) hL))
    ((horb τ ⟨hτ.1, htε⟩ x (hx _ le_rfl) θ hθ).trans (mul_le_mul_of_nonneg_left hpow hC))

theorem near (hs : d.ScalarBound 1 (d.Ψ - d.mean)) (i : Fin 3) :
    d.ScalarBound 1 (fun x => G x i - x i) := by
  let g : Signal := fun y => ((G (d.χ y) i - d.χ y i : ℝ) : ℂ)
  have hs' : ∀ y ∈ region a, ContDiffAt ℝ ∞ g y := by
    intro y hy
    have hχ := (hv.chart _ (region_box h.le hy)).1
    have hG := (h.smooth.contDiffAt
      ((chi_open hv h.le).mem_nhds (mem_image_of_mem d.χ hy))).comp y hχ
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp y
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp y (hG.sub hχ))
  refine d.bound_of_family hv {g} (half_pos h.width) ((half_le_self h.width.le).trans h.le)
    ?_ ?_ ?_
  · rintro _ rfl y hy
    exact hs' _ (strip_region (half_lt_self h.width) hy)
  · intro j
    have hL : ∀ y ∈ region a, g (y + (0, d.L, 0)) = g y := by
      intro y hy
      simp only [g, d.chart_add_L hv (region_box h.le hy)]
    have hπ : ∀ y ∈ region a, g (y + (0, 0, 2 * π)) = g y := by
      intro y hy
      simp only [g, d.chart_add_two_pi hv (region_box h.le hy)]
    obtain ⟨C, hC⟩ := periodic_bound h.width hv.length hs' hL hπ j
    refine ⟨C, a/2, half_pos h.width, ?_⟩
    rintro τ hτ _ rfl y hy
    exact hC y ⟨⟨hy.1.1, hy.1.2.trans hτ.2⟩, trivial⟩
  · intro b hb hb'
    obtain ⟨C, η, hη, hC⟩ := h.near_zero hv hs b hb hb'
    refine ⟨C, η, hη, ?_⟩
    rintro τ hτ _ rfl y hy
    simp only [g, Complex.norm_real]
    refine (PiLp.norm_apply_le (G (d.χ y) - d.χ y) i).trans ?_
    rw [← dist_eq_norm]
    exact hC _ hτ _ hy

end Param

end QS.FlatFrontierLevel
