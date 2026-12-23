module

public import QS.Proofs.FlatFrontierFixedPulled
import QS.Proofs.FlatFrontierPhaseSource
import Mathlib.Analysis.Convex.Basic

/-! The zero source case, including isolated inactive levels. -/

public section

namespace QS.FlatFixed

open Set Filter Topology FrontierStrip FlatCollar Meridian Meridian.Fixed
open scoped ContDiff

theorem Est.vanish {P : Budget} {A : Set ℝ} {f : Field}
    (h₀ : ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K, P ψ K → 0 ≤ K)
    (he : ∀ᶠ ψ in 𝓝[>] (0:ℝ), ψ ∈ A → ∀ m : ℝ, f (ψ,m) = 0) : Est (FlatFixed.cut P A) f := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h₀,he] with ψ hp hz
  intro K hK m
  rw [hz hK.2 m,norm_zero,one_mul]
  exact hp _ hK.1

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {g : Scalar} {ψ : ℝ} {k : ℤ × ℤ}

include hv

omit hv in
theorem zero_mode (hg : ∀ m φ, g (d.χ (ψ,m,φ)) = 0)
    (n : ℤ) (m : ℝ) : d.fieldMode g n (ψ,m) = 0 := by
  simp only [fieldMode,modesOf,hg,Complex.ofReal_zero]
  change fourierCoeffOn Real.two_pi_pos (0 : ℝ → ℂ) n = 0
  simp [fourierCoeffOn_eq_integral]

theorem active_cover (hj : IsodynamicJoinShear)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i)
    (hk : d.IsComplement k) (hε : 0 < ε) :
    ∀ᶠ ψ in 𝓝[>] (0:ℝ), ψ ∈ d.active → ∃ J r, d.IsSlopeComponent ε k J r ∧ ψ ∈ J := by
  obtain ⟨a,ha,ho,hline,-⟩ := FlatFrontierComponents.components hj d hv hjet k hk
  filter_upwards [Ioo_mem_nhdsGT ha.1, Ioo_mem_nhdsGT hε] with ψ h₁ h₂
  intro hm
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    ((ho.inter isOpen_Ioo).mem_nhds (show ψ ∈ (d.active ∩ Ioo 0 a) ∩ Ioo 0 ε from ⟨⟨hm,h₁⟩,h₂⟩))
  let J := Metric.ball ψ δ
  have hc : IsPreconnected J := (convex_ball _ _).isPreconnected
  obtain ⟨r,-,hσ,hs⟩ := hline J (hd.trans inter_subset_left) hc
  exact ⟨J,r,⟨fun _ h => ⟨(hd h).1.1,(hd h).2⟩,Metric.isOpen_ball,hc,hσ,hs⟩,
    Metric.mem_ball_self hδ⟩

include hG

theorem on_label (hψ : ψ ∈ Icc 0 ε) (m φ : ℝ) :
    G (d.χ (ψ,m,φ)) ∈ d.V ∧ d.Ψ (G (d.χ (ψ,m,φ))) = ψ := by
  have hs : d.χ (ψ,m,φ) ∈ d.slab ε := ⟨_,⟨hψ,trivial⟩,rfl⟩
  exact ⟨hG.maps _ hs,(hG.level _ hs).trans
    (hv.chart _ ⟨box_of hv hG.le_width hψ,trivial⟩).2.2.2.1⟩

theorem flat_mode (hψ : ψ ∈ Icc 0 ε)
    (hg : ∀ x ∈ d.V, d.Ψ x = ψ → ∀ j, iteratedFDeriv ℝ j g x = 0)
    (n : ℤ) (m : ℝ) : d.fieldMode (g ∘ G) n (ψ,m) = 0 := by
  refine zero_mode ?_ n m
  intro t φ
  have he := on_label hv hG hψ t φ
  have h := hg _ he.1 he.2 0
  rwa [← norm_eq_zero,norm_iteratedFDeriv_zero,norm_eq_zero] at h

theorem sigma_zero (hψ : ψ ∈ Ioc 0 ε) (hi : ψ ∉ d.active)
    (n : ℤ) (m : ℝ) : d.sigmaMode G n (ψ,m) = 0 := by
  exact flat_mode hv hG ⟨hψ.1.le,hψ.2⟩ (g := d.sigmaA)
    (fun x hx he j => Classical.byContradiction fun hn => hi ⟨hψ.1,x,hx,he,j,hn⟩) n m

/-- Only use the transverse derivative at the specified level. No openness
of the inactive set is assumed. -/
theorem sigma_x_zero (hψ : ψ ∈ Ioo 0 ε) (hi : ψ ∉ d.active)
    (n : ℤ) (m : ℝ) : chartX (d.sigmaMode G n) (ψ,m) = 0 := by
  let a := d.sigmaA ∘ G
  have hs := pulled_smooth hv hG hv.sigma_smooth
  have hr := regular_inside hv hG.le_width
  have hy : (ψ,m).1 ∈ Ioo (-d.ε) d.ε :=
    ⟨(neg_neg_of_pos hv.width).trans hψ.1,hψ.2.trans_le hG.le_width⟩
  have hx : d.base (ψ,m) ∈ inside d ε := ⟨(ψ,m,0),⟨hψ,trivial⟩,rfl⟩
  have hc := (hr.diff (smooth_coeff hr hs n 1) hx).hasFDerivAt
  have hd := hc.comp_hasDerivAt ψ (hv.radial_deriv (m := m) (φ := 0) (Ioo_subset_Icc_self hy))
  have ht : Tendsto (fun z : ℝ => (z,m)) (𝓝 ψ) (𝓝 (ψ,m)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have he := (local_coeff (g := a) (n := n) hv hy).comp_tendsto ht
  have hh : chartX (d.sigmaMode G n) (ψ,m) =
      dir d.frame.X (coeff d.frame n 1 a) (d.base (ψ,m)) :=
    (hd.congr_of_eventuallyEq he).deriv
  rw [hh,coeff_dir hr hs hx (hr.equiv_X hx),← base_coeff hv (Ioo_subset_Icc_self hy)]
  refine zero_mode ?_ n m
  intro t φ
  let x := d.χ (ψ,t,φ)
  have hl := on_label hv hG (Ioo_subset_Icc_self hψ) t φ
  have hz : iteratedFDeriv ℝ 1 d.sigmaA (G x) = 0 :=
    Classical.byContradiction fun hn => hi ⟨hψ.1,_,hl.1,hl.2,1,hn⟩
  have hGd := (hG.smoothAt (x := x) (show x ∈ d.slab ε from
    ⟨_,⟨Ioo_subset_Icc_self hψ,trivial⟩,rfl⟩)).differentiableAt (by simp)
  have hσ := (hv.sigma_smooth.contDiffAt
    (hv.frontier.band.label.isOpen.mem_nhds hl.1)).differentiableAt (by simp)
  change fderiv ℝ (d.sigmaA ∘ G) x (d.frame.X x) = 0
  rw [fderiv_comp _ hσ hGd,ContinuousLinearMap.comp_apply]
  simpa only [iteratedFDeriv_one_apply,zero_apply] using
    congrArg (fun A => A (fun _ : Fin 1 => fderiv ℝ G x (d.frame.X x))) hz

end QS.FlatFixed
