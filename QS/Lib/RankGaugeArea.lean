module

public import QS.Lib.RankGaugePlane
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Prescribe the first coordinate and the signed area form independently.
No orientation of the incoming section is assumed. -/

@[expose] public section

namespace QS.RankDisk.Gauge

open Filter Set Topology DefiniteDisk.Chart
open scoped ContDiff

noncomputable section

theorem ftc {F : ℝ → ℝ} {V : Set ℝ} {a b : ℝ} (ho : IsOpen V)
    (hc : ContinuousOn F V) (hm : uIcc a b ⊆ V) :
    HasDerivAt (fun u => ∫ x in a..u, F x) (F b) b :=
  intervalIntegral.integral_hasDerivAt_right (hc.mono hm).intervalIntegrable
    (hc.stronglyMeasurableAtFilter ho b (hm right_mem_uIcc))
    (hc.continuousAt (ho.mem_nhds (hm right_mem_uIcc)))

theorem fst_jac {w : Plane → ℝ} {z : Plane} (h : DifferentiableAt ℝ w z) :
    jac (fun v => (v.1,w v)) z = part Y w z := by
  unfold jac
  rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk h.hasFDerivAt).fderiv]
  simp [det, X, Y, part]

theorem area_primitive {k : Plane → ℝ} (hk : Smooth k) :
    ∃ w : Plane → ℝ, Smooth w ∧ w 0 = 0 ∧ part Y w =ᶠ[𝓝 0] k := by
  obtain ⟨r, hr, h⟩ := hk.on_disc
  let w := fun z : Plane => ∫ t in (0 : ℝ)..z.2, k (z.1,t)
  have hm (z : Plane) (hz : z ∈ disc r) (t : ℝ) (ht : t ∈ uIcc 0 z.2) :
      (z.1,t) ∈ disc r := by
    change (z.1^2 + t^2) / 2 < r
    change (z.1^2 + z.2^2) / 2 < r at hz
    rcases mem_uIcc.mp ht with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> nlinarith
  have hs : ContDiffOn ℝ ∞ w (disc r) := by
    let f := fun (z : Plane) (t : ℝ) => k (z.1,t*z.2)
    have harg : ContDiffOn ℝ ∞ (fun u : Plane × ℝ => (u.1.1,u.2*u.1.2))
        (disc r ×ˢ uIcc 0 1) := by fun_prop
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (disc r ×ˢ uIcc 0 1) := by
      refine h.comp harg ?_
      rintro ⟨z,t⟩ ⟨hz,ht⟩
      apply hm z hz
      rw [uIcc_of_le zero_le_one] at ht
      change t * z.2 ∈ uIcc 0 z.2
      rcases le_total 0 z.2 with h | h
      · rw [uIcc_of_le h]
        exact ⟨mul_nonneg ht.1 h,mul_le_of_le_one_left h ht.2⟩
      · rw [uIcc_of_ge h]
        constructor <;> nlinarith [ht.1,ht.2]
    have he : w = fun z : Plane => z.2 • ∫ t in (0 : ℝ)..1, f z t := by
      funext z
      simpa only [zero_mul, one_mul] using
        (intervalIntegral.smul_integral_comp_mul_right (fun t => k (z.1,t))
          (a := 0) (b := 1) z.2).symm
    rw [he]
    exact contDiffOn_snd.smul (hf.parametric_intervalIntegral (open_disc _))
  refine ⟨w, smooth_of_disc hr hs, by simp [w], ?_⟩
  filter_upwards [(open_disc _).mem_nhds (zero_disc hr)] with z hz
  have ht : Continuous (fun t : ℝ => (z.1,t)) := by fun_prop
  have hc := h.continuousOn.comp ht.continuousOn (mapsTo_preimage _ _)
  have hw := (hs.contDiffAt ((open_disc r).mem_nhds hz)).differentiableAt (by simp)
  exact (Frame.hasDerivAt_line_snd hw.hasFDerivAt).unique
    (ftc ((open_disc r).preimage ht) hc (hm z hz))

theorem strength_inverse {x : Plane → ℝ} (hs : Smooth x) (h0 : x 0 = 0)
    (hn : fderiv ℝ x 0 ≠ 0) :
    ∃ G : Plane → Plane, Smooth G ∧ G 0 = 0 ∧ (∀ᶠ z in 𝓝 0, x (G z) = z.1) ∧
      jac G 0 ≠ 0 := by
  obtain ⟨p, hp, hd⟩ : ∃ p : Plane → ℝ, ContDiff ℝ ∞ p ∧ p 0 = 0 ∧
      jac (fun z => (x z,p z)) 0 ≠ 0 := by
    by_cases he : fderiv ℝ x 0 X = 0
    · have ht : fderiv ℝ x 0 Y ≠ 0 := by
        intro hh
        apply hn
        apply ContinuousLinearMap.ext
        intro z
        rw [lin (fderiv ℝ x 0) z, he, hh]
        simp
      refine ⟨Prod.fst,contDiff_fst,rfl,?_⟩
      unfold jac
      rw [(hs.diff.hasFDerivAt.prodMk (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:Plane)))).fderiv]
      simpa [det,X,Y] using ht
    · refine ⟨Prod.snd,contDiff_snd,rfl,?_⟩
      unfold jac
      rw [(hs.diff.hasFDerivAt.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (0:Plane)))).fderiv]
      simpa [det,X,Y] using he
  let T := fun z => (x z,p z)
  have ht : Smooth T := Filter.Eventually.mono hs fun _ h => h.prodMk hp.contDiffAt
  obtain ⟨G,hg,hg0,he⟩ := inverse ht (Prod.ext h0 hd.1) (det_inj hd.2)
  refine ⟨G,hg,hg0,he.mono (fun _ h => congrArg Prod.fst h), ?_⟩
  have h := (jac_inverse ht hg hg0 he).self_of_nhds
  exact right_ne_zero_of_mul (h ▸ one_ne_zero : jac T (G 0) * jac G 0 ≠ 0)

/-- Disk coordinates with prescribed abscissa and prescribed nonvanishing density. -/
theorem area_coordinates {x j : Plane → ℝ} (hs : Smooth x) (h0 : x 0 = 0)
    (hn : fderiv ℝ x 0 ≠ 0) (hj : Smooth j) (hj0 : j 0 ≠ 0) :
    ∃ T : Plane → Plane, Smooth T ∧ T 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, x (T z) = z.1 ∧ j (T z) * jac T z = 1 := by
  obtain ⟨G,hg,hg0,hx,hjn⟩ := strength_inverse hs h0 hn
  let k := fun z => j (G z) * jac G z
  have hk : Smooth k := by
    filter_upwards [hj.comp hg hg0, smooth_jac hg] with z h h'
    exact h.mul h'
  obtain ⟨w,hw,hw0,he⟩ := area_primitive hk
  let S := fun z : Plane => (z.1,w z)
  have hS : Smooth S := Filter.Eventually.mono hw fun _ h => contDiffAt_fst.prodMk h
  have hJ : jac S =ᶠ[𝓝 0] k := by
    filter_upwards [hw,he] with z hz h
    exact (fst_jac (hz.differentiableAt (by simp))).trans h
  have hne : jac S 0 ≠ 0 := by
    rw [hJ.eq_of_nhds]
    unfold k
    rw [hg0]
    exact mul_ne_zero hj0 hjn
  obtain ⟨V,hv,hv0,hvS⟩ := inverse hS (Prod.ext rfl hw0) (det_inj hne)
  refine ⟨G ∘ V,hg.comp hv hv0,by simp [hv0,hg0],?_⟩
  have ht := hv.tend hv0
  filter_upwards [ht.eventually hg, ht.eventually hx, ht.eventually hJ, hv, hvS,
    jac_inverse hS hv hv0 hvS] with z h h1 h2 h3 h4 h5
  refine ⟨h1.trans (show (S (V z)).1 = z.1 from congrArg Prod.fst h4), ?_⟩
  rw [jac_comp (h.differentiableAt (by simp)) (h3.differentiableAt (by simp)), ← mul_assoc]
  rwa [h2] at h5

end
end QS.RankDisk.Gauge
