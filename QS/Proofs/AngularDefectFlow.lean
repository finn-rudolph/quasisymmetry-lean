module

public import QS.Defs.ActionAverage
import QS.Lib.PeriodicMean
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A free circle action on an open set: orbits, pullback of the differential and orbit means.

For `IsFreeCircleAction V Φ K` on an open `V`: invariance of `V`, period `2π`, the chain rule
for invariant functions, the variational equation `∂ₜ DΦₜ(y)u = DK(Φₜ y) DΦₜ(y)u` from the
symmetric second derivative of `(t, y) ↦ Φ t y`, the time derivative of the pullback of `B♭`,
and smoothness and spatial derivatives of orbit integrals. -/

public section

namespace QS

open scoped ContDiff

namespace IsFreeCircleAction

variable {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {x : E3}

theorem mem (hΦ : IsFreeCircleAction V Φ K) (hx : x ∈ V) (v : ℝ) : Φ v x ∈ V := by
  rw [← hΦ.image_eq v]; exact Set.mem_image_of_mem _ hx

theorem period (hΦ : IsFreeCircleAction V Φ K) (hx : x ∈ V) : Φ (2 * Real.pi) x = x :=
  (hΦ.free x hx _).2 ⟨1, by push_cast; ring⟩

theorem comp_apply (hΦ : IsFreeCircleAction V Φ K) (hx : x ∈ V) (u v : ℝ) :
    Φ u (Φ v x) = Φ (u + v) x :=
  (hΦ.add x hx u v).symm

theorem add_period (hΦ : IsFreeCircleAction V Φ K) (hx : x ∈ V) (v : ℝ) :
    Φ (v + 2 * Real.pi) x = Φ v x := by
  rw [hΦ.add x hx, hΦ.period hx]

theorem periodic_comp {F : Type*} (hΦ : IsFreeCircleAction V Φ K) (hx : x ∈ V) (f : E3 → F) :
    Function.Periodic (fun v => f (Φ v x)) (2 * Real.pi) := fun v => by
  simp only [hΦ.add_period hx]

theorem continuous_orbit (hΦ : IsFreeCircleAction V Φ K) (hx : x ∈ V) :
    Continuous fun v => Φ v x :=
  continuous_iff_continuousAt.2 fun v => (hΦ.velocity x hx v).continuousAt

theorem continuous_comp {F : Type*} [TopologicalSpace F] (hΦ : IsFreeCircleAction V Φ K)
    (hx : x ∈ V) {f : E3 → F} (hf : ContinuousOn f V) : Continuous fun v => f (Φ v x) :=
  hf.comp_continuous (hΦ.continuous_orbit hx) fun v => hΦ.mem hx v

theorem contDiffAt_uncurry (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) (hx : x ∈ V)
    (v : ℝ) : ContDiffAt ℝ ∞ (Function.uncurry Φ) (v, x) :=
  hΦ.smooth.contDiffAt ((isOpen_univ.prod hV).mem_nhds ⟨trivial, hx⟩)

theorem contDiffOn_slice (hΦ : IsFreeCircleAction V Φ K) (v : ℝ) : ContDiffOn ℝ ∞ (Φ v) V := by
  have : Φ v = Function.uncurry Φ ∘ fun y => (v, y) := rfl
  rw [this]
  exact hΦ.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun y hy => ⟨trivial, hy⟩)

theorem differentiableAt_slice (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) (hx : x ∈ V)
    (v : ℝ) : DifferentiableAt ℝ (Φ v) x :=
  ((hΦ.contDiffOn_slice v).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)

theorem differentiableAt_generator (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V)
    (hx : x ∈ V) : DifferentiableAt ℝ K x :=
  (hΦ.generator_smooth.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)

/-- The time derivative of a function along an orbit. -/
theorem hasDerivAt_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hΦ : IsFreeCircleAction V Φ K) (hx : x ∈ V) {f : E3 → F} {t : ℝ}
    (hf : DifferentiableAt ℝ f (Φ t x)) :
    HasDerivAt (fun t => f (Φ t x)) (fderiv ℝ f (Φ t x) (K (Φ t x))) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (hΦ.velocity x hx t)

/-- The chain rule for a function invariant under one map of the action. -/
theorem fderiv_invariant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) {f : E3 → F} {v : ℝ}
    (hf : ∀ y ∈ V, f (Φ v y) = f y) (hx : x ∈ V) (hfd : DifferentiableAt ℝ f (Φ v x)) (w : E3) :
    fderiv ℝ f (Φ v x) (fderiv ℝ (Φ v) x w) = fderiv ℝ f x w := by
  have h1 : (fun y => f (Φ v y)) =ᶠ[nhds x] f := Filter.eventually_of_mem (hV.mem_nhds hx) hf
  have h2 := fderiv_comp x hfd (hΦ.differentiableAt_slice hV hx v)
  rw [← h1.fderiv_eq, show (fun y => f (Φ v y)) = f ∘ Φ v from rfl, h2]
  rfl

theorem fderiv_eq_self {v : ℝ} (hV : IsOpen V) (hv : ∀ y ∈ V, Φ v y = y) (hx : x ∈ V)
    (w : E3) : fderiv ℝ (Φ v) x w = w := by
  have : Φ v =ᶠ[nhds x] id := Filter.eventually_of_mem (hV.mem_nhds hx) hv
  rw [this.fderiv_eq, fderiv_id]; rfl

theorem fderiv_period (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) (hx : x ∈ V) (w : E3) :
    fderiv ℝ (Φ (2 * Real.pi)) x w = w :=
  fderiv_eq_self hV (fun _ hy => hΦ.period hy) hx w

theorem fderiv_zero (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) (hx : x ∈ V) (w : E3) :
    fderiv ℝ (Φ 0) x w = w :=
  fderiv_eq_self hV (fun y hy => hΦ.zero y hy) hx w

private theorem minSmoothness_two_le_top : minSmoothness ℝ 2 ≤ ∞ := by
  simp [minSmoothness_of_isRCLikeNormedField]

/-- The spatial partial derivative of the uncurried action. -/
theorem fderiv_slice_eq (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) {r : ℝ} {z : E3}
    (hz : z ∈ V) (u : E3) :
    fderiv ℝ (Φ r) z u = fderiv ℝ (Function.uncurry Φ) (r, z) ((0 : ℝ), u) := by
  have hd : DifferentiableAt ℝ (Function.uncurry Φ) (r, z) :=
    (hΦ.contDiffAt_uncurry hV hz r).differentiableAt (by simp)
  have := hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) r z)
  rw [show Φ r = Function.uncurry Φ ∘ (fun z' => (r, z')) from rfl, this.fderiv]
  rfl

/-- The time partial derivative of the uncurried action. -/
theorem fderiv_time_eq (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) {r : ℝ} {z : E3}
    (hz : z ∈ V) : fderiv ℝ (Function.uncurry Φ) (r, z) ((1 : ℝ), (0 : E3)) = K (Φ r z) := by
  have hd : DifferentiableAt ℝ (Function.uncurry Φ) (r, z) :=
    (hΦ.contDiffAt_uncurry hV hz r).differentiableAt (by simp)
  have hin : HasDerivAt (fun r' : ℝ => (r', z)) ((1 : ℝ), (0 : E3)) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r z)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt r hin
  exact h1.unique (hΦ.velocity z hz r)

/-- The variational equation `∂ₜ DΦₜ(y)u = DK(Φₜ y) DΦₜ(y)u`. -/
theorem hasDerivAt_fderiv_apply (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) {y : E3}
    (hy : y ∈ V) (u : E3) (t : ℝ) :
    HasDerivAt (fun t => fderiv ℝ (Φ t) y u) (fderiv ℝ K (Φ t y) (fderiv ℝ (Φ t) y u)) t := by
  set f := Function.uncurry Φ with hf_def
  have hc2 := hΦ.contDiffAt_uncurry hV hy t
  have hD : DifferentiableAt ℝ (fderiv ℝ f) (t, y) :=
    (hc2.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hsymm := hc2.isSymmSndFDerivAt minSmoothness_two_le_top
  have hin : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : E3)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have h1 : HasDerivAt (fun r => fderiv ℝ f (r, y)) (fderiv ℝ (fderiv ℝ f) (t, y) (1, 0)) t :=
    hD.hasFDerivAt.comp_hasDerivAt t hin
  have h2 : HasDerivAt (fun r => fderiv ℝ f (r, y) ((0 : ℝ), u))
      (fderiv ℝ (fderiv ℝ f) (t, y) (1, 0) ((0 : ℝ), u)) t :=
    (ContinuousLinearMap.apply ℝ E3 ((0 : ℝ), u)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : fderiv ℝ (fderiv ℝ f) (t, y) ((0 : ℝ), u) ((1 : ℝ), (0 : E3)) =
      fderiv ℝ K (Φ t y) (fderiv ℝ (Φ t) y u) := by
    have hA : HasFDerivAt (fun z => fderiv ℝ f (t, z) ((1 : ℝ), (0 : E3)))
        ((ContinuousLinearMap.apply ℝ E3 ((1 : ℝ), (0 : E3))).comp
          ((fderiv ℝ (fderiv ℝ f) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E3))) y :=
      (ContinuousLinearMap.apply ℝ E3 ((1 : ℝ), (0 : E3))).hasFDerivAt.comp y
        (hD.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y))
    have hK : DifferentiableAt ℝ K (Φ t y) := hΦ.differentiableAt_generator hV (hΦ.mem hy t)
    have hB : HasFDerivAt (fun z => K (Φ t z)) ((fderiv ℝ K (Φ t y)).comp (fderiv ℝ (Φ t) y)) y :=
      hK.hasFDerivAt.comp y (hΦ.differentiableAt_slice hV hy t).hasFDerivAt
    have heq : (fun z => K (Φ t z)) =ᶠ[nhds y] fun z => fderiv ℝ f (t, z) ((1 : ℝ), (0 : E3)) :=
      Filter.eventually_of_mem (hV.mem_nhds hy) (fun z hz => (hΦ.fderiv_time_eq hV hz).symm)
    have := congrArg (fun L : E3 →L[ℝ] E3 => L u) ((hA.congr_of_eventuallyEq heq).unique hB)
    simpa using this
  rw [hsymm, h3] at h2
  have hfun : (fun t => fderiv ℝ (Φ t) y u) = fun r => fderiv ℝ f (r, y) ((0 : ℝ), u) := by
    funext r; exact hΦ.fderiv_slice_eq hV hy u
  rw [hfun]
  exact h2

/-- The time derivative of the pullback of `B♭` is the pullback of its Lie derivative. -/
theorem hasDerivAt_pullback_form (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) {B : E3 → E3}
    (hB : ContDiffOn ℝ ∞ B V) {y : E3} (hy : y ∈ V) (u : E3) (t : ℝ) :
    HasDerivAt (fun t => inner ℝ (B (Φ t y)) (fderiv ℝ (Φ t) y u))
      (lieMagneticForm B K (Φ t y) (fderiv ℝ (Φ t) y u)) t := by
  have hBd : DifferentiableAt ℝ B (Φ t y) :=
    (hB.contDiffAt (hV.mem_nhds (hΦ.mem hy t))).differentiableAt (by simp)
  have h1 := hΦ.hasDerivAt_comp hy hBd
  have h2 := hΦ.hasDerivAt_fderiv_apply hV hy u t
  have := h1.inner ℝ h2
  unfold lieMagneticForm
  convert this using 1
  rw [add_comm]

/-! ### Orbit integrals -/

theorem contDiffOn_orbit_integrand {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hΦ : IsFreeCircleAction V Φ K) {f : E3 → F} (hf : ContDiffOn ℝ ∞ f V) :
    ContDiffOn ℝ ∞ (fun q : E3 × ℝ => f (Φ q.2 q.1)) (V ×ˢ Set.univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : E3 × ℝ => Function.uncurry Φ (q.2, q.1)) (V ×ˢ Set.univ) :=
    hΦ.smooth.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun q hq => ⟨trivial, hq.1⟩)
  exact hf.comp h1 (fun q hq => hΦ.mem hq.1 q.2)

theorem contDiffOn_weighted_integral (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V)
    {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f V) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContDiffOn ℝ ∞ (fun x => ∫ v in (0 : ℝ)..2 * Real.pi, c v * f (Φ v x)) V := by
  have h : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun x v => c v * f (Φ v x)) (V ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
    ((hc.comp contDiff_snd).contDiffOn.mul (hΦ.contDiffOn_orbit_integrand hf)).mono
      (Set.prod_mono le_rfl (Set.subset_univ _))
  exact ContDiffOn.parametric_intervalIntegral hV h

theorem contDiffOn_actionMean (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) : ContDiffOn ℝ ∞ (actionMean Φ f) V := by
  have h := (hΦ.contDiffOn_weighted_integral hV hf (c := fun _ => 1) contDiff_const).div_const
    (2 * Real.pi)
  exact h.congr fun y _ => by simp [actionMean]

theorem contDiffOn_defectWeighted (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) :
    ContDiffOn ℝ ∞ (fun x => -(∫ v in (0 : ℝ)..2 * Real.pi, v * f (Φ v x)) / (2 * Real.pi)) V :=
  ((hΦ.contDiffOn_weighted_integral hV hf (c := id) contDiff_id).neg).div_const _

theorem contDiffOn_meanMagneticForm (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V)
    {B : E3 → E3} (hB : ContDiffOn ℝ ∞ B V) (w : E3) :
    ContDiffOn ℝ ∞ (fun x => meanMagneticForm B Φ x w) V := by
  have hW : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry Φ)) (Set.univ ×ˢ V) :=
    hΦ.smooth.fderiv_of_isOpen hW (by simp)
  have hD' : ContDiffOn ℝ ∞ (fun q : E3 × ℝ => fderiv ℝ (Function.uncurry Φ) (q.2, q.1))
      (V ×ˢ Set.univ) :=
    hD.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun q hq => ⟨trivial, hq.1⟩)
  have hDw : ContDiffOn ℝ ∞ (fun q : E3 × ℝ => fderiv ℝ (Φ q.2) q.1 w) (V ×ˢ Set.univ) := by
    refine (hD'.clm_apply contDiffOn_const (g := fun _ => ((0 : ℝ), w))).congr ?_
    intro q hq
    exact hΦ.fderiv_slice_eq hV hq.1 w
  have h : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun x v => inner ℝ (B (Φ v x)) (fderiv ℝ (Φ v) x w))
      (V ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
    ((hΦ.contDiffOn_orbit_integrand hB).inner ℝ hDw).mono
      (Set.prod_mono le_rfl (Set.subset_univ _))
  exact (ContDiffOn.parametric_intervalIntegral hV h).div_const _

/-- Differentiation of a weighted orbit integral in a spatial direction. -/
theorem fderiv_weighted_integral (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hx : x ∈ V) (w : E3) :
    fderiv ℝ (fun y => ∫ v in (0 : ℝ)..2 * Real.pi, c v * f (Φ v y)) x w =
      ∫ v in (0 : ℝ)..2 * Real.pi, c v * fderiv ℝ f (Φ v x) (fderiv ℝ (Φ v) x w) := by
  set G : E3 → ℝ → ℝ := fun y v => c v * f (Φ v y)
  have hG : ContDiffOn ℝ ∞ (Function.uncurry G) (V ×ˢ Set.univ) :=
    (hc.comp contDiff_snd).contDiffOn.mul (hΦ.contDiffOn_orbit_integrand hf)
  have hG1 : ContDiffOn ℝ 1 (Function.uncurry G) (V ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
    (hG.of_le (by simp)).mono (Set.prod_mono le_rfl (Set.subset_univ _))
  have hder := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (hV.mem_nhds hx) hG1
  have hcont : ContinuousOn (fun q : E3 × ℝ => fderiv ℝ (fun y => G y q.2) q.1)
      (V ×ˢ Set.univ) :=
    (ContDiffOn.fderiv_left hV (n := 0) (hG.of_le (by simp))).continuousOn
  have hint : IntervalIntegrable (fun v => fderiv ℝ (fun y => G y v) x) MeasureTheory.volume 0
      (2 * Real.pi) := by
    apply ContinuousOn.intervalIntegrable
    exact (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v _ => ⟨hx, trivial⟩))
  rw [hder.fderiv, ContinuousLinearMap.intervalIntegral_apply hint]
  congr 1
  funext v
  have hfd : DifferentiableAt ℝ f (Φ v x) :=
    (hf.contDiffAt (hV.mem_nhds (hΦ.mem hx v))).differentiableAt (by simp)
  have hcomp : DifferentiableAt ℝ (fun y => f (Φ v y)) x :=
    hfd.comp x (hΦ.differentiableAt_slice hV hx v)
  simp only [G]
  rw [fderiv_const_mul hcomp, smul_apply, smul_eq_mul,
    show (fun y => f (Φ v y)) = f ∘ Φ v from rfl, fderiv_comp x hfd
      (hΦ.differentiableAt_slice hV hx v)]
  rfl

/-- The spatial derivative of an orbit mean. -/
theorem fderiv_actionMean (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (hx : x ∈ V) (w : E3) :
    fderiv ℝ (actionMean Φ f) x w =
      (∫ v in (0 : ℝ)..2 * Real.pi, fderiv ℝ f (Φ v x) (fderiv ℝ (Φ v) x w)) / (2 * Real.pi) := by
  have hd : DifferentiableAt ℝ (fun y => ∫ v in (0 : ℝ)..2 * Real.pi, (fun _ => (1 : ℝ)) v *
      f (Φ v y)) x :=
    ((hΦ.contDiffOn_weighted_integral hV hf contDiff_const).contDiffAt
      (hV.mem_nhds hx)).differentiableAt (by simp)
  have h := hΦ.fderiv_weighted_integral hV hf (c := fun _ => 1) contDiff_const hx w
  simp only [one_mul] at h hd
  have : actionMean Φ f = fun y => (∫ v in (0 : ℝ)..2 * Real.pi, f (Φ v y)) / (2 * Real.pi) := rfl
  have e : (fun y => (∫ v in (0 : ℝ)..2 * Real.pi, f (Φ v y)) / (2 * Real.pi)) =
      fun y => (∫ v in (0 : ℝ)..2 * Real.pi, f (Φ v y)) * (2 * Real.pi)⁻¹ := by
    funext y; rw [div_eq_mul_inv]
  rw [this, e, fderiv_mul_const hd, smul_apply, h, smul_eq_mul]
  ring

/-- The spatial derivative of the weighted defect integral. -/
theorem fderiv_defectWeighted (hΦ : IsFreeCircleAction V Φ K) (hV : IsOpen V) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (hx : x ∈ V) (w : E3) :
    fderiv ℝ (fun y => -(∫ v in (0 : ℝ)..2 * Real.pi, v * f (Φ v y)) / (2 * Real.pi)) x w =
      -(∫ v in (0 : ℝ)..2 * Real.pi, v * fderiv ℝ f (Φ v x) (fderiv ℝ (Φ v) x w)) /
        (2 * Real.pi) := by
  have hd : DifferentiableAt ℝ (fun y => ∫ v in (0 : ℝ)..2 * Real.pi, id v * f (Φ v y)) x :=
    ((hΦ.contDiffOn_weighted_integral hV hf (c := id) contDiff_id).contDiffAt
      (hV.mem_nhds hx)).differentiableAt (by simp)
  have h := hΦ.fderiv_weighted_integral hV hf (c := id) contDiff_id hx w
  simp only [id] at h hd
  have e : (fun y => -(∫ v in (0 : ℝ)..2 * Real.pi, v * f (Φ v y)) / (2 * Real.pi)) =
      fun y => (∫ v in (0 : ℝ)..2 * Real.pi, v * f (Φ v y)) * (-(2 * Real.pi)⁻¹) := by
    funext y; ring
  rw [e, fderiv_mul_const hd, smul_apply, h, smul_eq_mul]
  ring

/-- The orbit mean is invariant under the action. -/
theorem actionMean_comp (hΦ : IsFreeCircleAction V Φ K) (hx : x ∈ V) (f : E3 → ℝ) (v : ℝ) :
    actionMean Φ f (Φ v x) = actionMean Φ f x := by
  unfold actionMean
  congr 1
  have : ∀ u, f (Φ u (Φ v x)) = (fun u => f (Φ u x)) (u + v) := fun u => by
    simp only [hΦ.comp_apply hx]
  simp_rw [this]
  exact integral_period_shift (hΦ.periodic_comp hx f) v

/-- A function constant along the orbit equals its mean there. -/
theorem actionMean_of_orbit (f : E3 → ℝ) (h : ∀ v, f (Φ v x) = f x) :
    actionMean Φ f x = f x := by
  unfold actionMean
  simp_rw [h]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [Real.pi_pos.ne']
  ring

end IsFreeCircleAction

end QS
