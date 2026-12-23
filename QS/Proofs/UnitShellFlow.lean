module

public import QS.Lib.CauchyKovalevskayaTube
public import QS.Lib.CauchyKovalevskayaCurve
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Order.ToIntervalMod

/-! Normal-flow flux coordinates around a closed regular level curve of an analytic
function, from the analytic Cauchy–Kovalevskaya theorem (no ODE flow theory).

In the normal coordinates `X (t, s) = γ s + t ν s` the flow lines of `∇ψ` are graphs
`s = m + v (t, m)` over `t`, where `v_t = c (t, m + v)` with `c = ⟨∇ψ, X_s⟩/(|X_s|² ⟨∇ψ, ν⟩)`.
Differentiated once, this is the periodic Cauchy problem `v_tt = c_t + c_s v_t`, `v = 0`,
`v_t = c (0, ·)`, solved by `QS.CauchyKovalevskaya`; the first-order equation follows since
`v_t - c (t, m + v)` has zero `t`-derivative and vanishes at `t = 0`. Along each flow line the
flux `ψ` is strictly increasing in `t`, and inverting it gives `Y (r, m)`.

The tube construction follows `QS/Lib/CauchyKovalevskayaCurve.lean`. -/

@[expose] public section

namespace QS.UnitShell.Flow

open Filter Topology Set QS.CK
open scoped ContDiff

variable {L : ℝ} {γ ν : ℝ → ℝ × ℝ}

theorem hasDerivAt_γ (hc : NormalCurve L γ ν) (s : ℝ) : HasDerivAt γ (deriv γ s) s :=
  (hc.analytic s).differentiableAt.hasDerivAt

theorem hasDerivAt_ν (hc : NormalCurve L γ ν) (s : ℝ) : HasDerivAt ν (deriv ν s) s :=
  (hc.normal_analytic s).differentiableAt.hasDerivAt

theorem normal_deriv (hc : NormalCurve L γ ν) (s : ℝ) :
    (ν s).1 * (deriv ν s).1 + (ν s).2 * (deriv ν s).2 = 0 := by
  have h := ((Tube.hasDerivAt_fst' (hasDerivAt_ν hc s)).pow 2).add
    ((Tube.hasDerivAt_snd' (hasDerivAt_ν hc s)).pow 2)
  have h0 : HasDerivAt (fun s => (ν s).1 ^ 2 + (ν s).2 ^ 2) 0 s := by
    have : (fun s => (ν s).1 ^ 2 + (ν s).2 ^ 2) = fun _ => (1 : ℝ) := funext hc.unit
    rw [this]; exact hasDerivAt_const _ _
  have := h.unique h0
  norm_num at this
  linear_combination this / 2

theorem tangent_normal (hc : NormalCurve L γ ν) (q : ℝ × ℝ) :
    (tangent γ ν q).1 * (ν q.2).1 + (tangent γ ν q).2 * (ν q.2).2 = 0 := by
  have h1 := hc.orthogonal q.2
  have h2 := normal_deriv hc q.2
  simp only [tangent, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination h1 + q.1 * h2

theorem tube_t (t s : ℝ) : HasDerivAt (fun t => tube γ ν (t, s)) (ν s) t := by
  have := ((hasDerivAt_id t).smul_const (ν s)).const_add (γ s)
  simpa [tube] using this

theorem tube_s (hc : NormalCurve L γ ν) (t s : ℝ) :
    HasDerivAt (fun s => tube γ ν (t, s)) (tangent γ ν (t, s)) s :=
  (hasDerivAt_γ hc s).add ((hasDerivAt_ν hc s).const_smul t)

theorem analyticAt_tube (hc : NormalCurve L γ ν) (q : ℝ × ℝ) : AnalyticAt ℝ (tube γ ν) q := by
  have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ => γ q.2) q := (hc.analytic q.2).comp analyticAt_snd
  have h2 : AnalyticAt ℝ (fun q : ℝ × ℝ => ν q.2) q :=
    (hc.normal_analytic q.2).comp analyticAt_snd
  exact h1.add ((analyticAt_fst).smul h2)

theorem analyticAt_tangent (hc : NormalCurve L γ ν) (q : ℝ × ℝ) :
    AnalyticAt ℝ (tangent γ ν) q := by
  have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ => deriv γ q.2) q :=
    (hc.analytic q.2).deriv.comp analyticAt_snd
  have h2 : AnalyticAt ℝ (fun q : ℝ × ℝ => deriv ν q.2) q :=
    (hc.normal_analytic q.2).deriv.comp analyticAt_snd
  exact h1.add ((analyticAt_fst).smul h2)

theorem analyticAt_weight (hc : NormalCurve L γ ν) (q : ℝ × ℝ) :
    AnalyticAt ℝ (weight γ ν) q := by
  have hT := analyticAt_tangent hc q
  have h1 : AnalyticAt ℝ (fun q => (tangent γ ν q).1) q :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hT
  have h2 : AnalyticAt ℝ (fun q => (tangent γ ν q).2) q :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hT
  exact (h1.pow 2).add (h2.pow 2)

theorem weight_pos0 (hc : NormalCurve L γ ν) (s : ℝ) : 0 < weight γ ν (0, s) := by
  simpa [weight, tangent] using hc.regular s

theorem deriv_periodic {f : ℝ → ℝ × ℝ} (hf : Function.Periodic f L) (s : ℝ) :
    deriv f (s + L) = deriv f s := by
  rw [← deriv_comp_add_const, show (fun x => f (x + L)) = f from funext hf]

theorem tube_periodic (hc : NormalCurve L γ ν) (t s : ℝ) :
    tube γ ν (t, s + L) = tube γ ν (t, s) := by
  simp only [tube, hc.periodic s, hc.normal_periodic s]

theorem tangent_periodic (hc : NormalCurve L γ ν) (t s : ℝ) :
    tangent γ ν (t, s + L) = tangent γ ν (t, s) := by
  simp only [tangent, deriv_periodic hc.periodic s, deriv_periodic hc.normal_periodic s]

theorem weight_periodic (hc : NormalCurve L γ ν) (t s : ℝ) :
    weight γ ν (t, s + L) = weight γ ν (t, s) := by
  simp only [weight, tangent_periodic hc]

theorem fderiv_tube (hc : NormalCurve L γ ν) (q v : ℝ × ℝ) :
    fderiv ℝ (tube γ ν) q v = v.1 • ν q.2 + v.2 • tangent γ ν q := by
  have hd := (analyticAt_tube hc q).differentiableAt
  rw [Tube.vec_expand (fderiv ℝ (tube γ ν) q) v, Tube.fderiv_apply_e₁ hd (tube_t q.1 q.2),
    Tube.fderiv_apply_e₂ hd (tube_s hc q.1 q.2)]

theorem exists_equiv (hc : NormalCurve L γ ν) (q : ℝ × ℝ) (hq : 0 < weight γ ν q) :
    ∃ i : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), (i : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ (tube γ ν) q := by
  have hU : (ν q.2).1 ^ 2 + (ν q.2).2 ^ 2 = 1 := hc.unit q.2
  have hO := tangent_normal hc q
  have hw : (tangent γ ν q).1 ^ 2 + (tangent γ ν q).2 ^ 2 ≠ 0 := hq.ne'
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = ((tangent γ ν q).1 ^ 2 + (tangent γ ν q).2 ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  have hinv : ((tangent γ ν q).1 ^ 2 + (tangent γ ν q).2 ^ 2) * W = 1 := by
    rw [hWdef]; exact mul_inv_cancel₀ hw
  let inv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((ν q.2).1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (ν q.2).2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (((tangent γ ν q).1 * W) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((tangent γ ν q).2 * W) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hinvapp : ∀ y : ℝ × ℝ, inv y = ((ν q.2).1 * y.1 + (ν q.2).2 * y.2,
      (tangent γ ν q).1 * W * y.1 + (tangent γ ν q).2 * W * y.2) := fun y => by
    simp [inv]
  refine ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ (tube γ ν) q) inv ?_ ?_, rfl⟩
  · intro v
    rw [fderiv_tube hc, hinvapp]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ext
    · linear_combination v.1 * hU + v.2 * hO
    · linear_combination (v.1 * W) * hO + v.2 * hinv
  · intro y
    rw [fderiv_tube hc, hinvapp]
    obtain ⟨e1, e2⟩ := Tube.frame_decomp hU hO y.1 y.2
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination (-W) * e1 + (y.1 - (y.1 * (ν q.2).1 + y.2 * (ν q.2).2) * (ν q.2).1) *
        hinv
    · linear_combination (-W) * e2 + (y.2 - (y.1 * (ν q.2).1 + y.2 * (ν q.2).2) * (ν q.2).2) *
        hinv

/-- Local injectivity of the normal coordinates where the weight is positive. -/
theorem injOn_tube (hc : NormalCurve L γ ν) (q : ℝ × ℝ) (hq : 0 < weight γ ν q) :
    ∃ N ∈ 𝓝 q, InjOn (tube γ ν) N := by
  obtain ⟨i, hi⟩ := exists_equiv hc q hq
  have hs : HasStrictFDerivAt (tube γ ν) (i : ℝ × ℝ →L[ℝ] ℝ × ℝ) q :=
    hi ▸ (analyticAt_tube hc q).hasStrictFDerivAt
  exact ⟨_, (hs.toOpenPartialHomeomorph _).open_source.mem_nhds
    hs.mem_toOpenPartialHomeomorph_source, (hs.toOpenPartialHomeomorph _).injOn⟩

/-! ### Strips -/

/-- Clamp into `[-c, c]`. -/
noncomputable def clamp (c t : ℝ) : ℝ := max (-c) (min t c)

theorem continuous_clamp (c : ℝ) : Continuous (clamp c) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clamp_of_mem {c t : ℝ} (h : t ∈ Icc (-c) c) : clamp c t = t := by
  simp only [clamp]
  rw [min_eq_left h.2, max_eq_right h.1]

theorem clamp_mem {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : clamp c t ∈ Icc (-c) c := by
  simp only [clamp, mem_Icc]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

/-- `exists_strip_pos` for a function continuous and periodic only on a strip. -/
theorem exists_strip_pos' (hL : 0 < L) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {w : ℝ × ℝ → ℝ}
    (hw : ContinuousOn w (strip ε₀)) (hper : ∀ t ∈ Ioo (-ε₀) ε₀, ∀ s, w (t, s + L) = w (t, s))
    (h0 : ∀ s, 0 < w (0, s)) : ∃ ε > 0, ε ≤ ε₀ ∧ ∀ q ∈ strip ε, 0 < w q := by
  set c := ε₀ / 2 with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hcl : ∀ t, clamp c t ∈ Ioo (-ε₀) ε₀ := fun t => by
    have := clamp_mem hc0 t
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  set w' : ℝ × ℝ → ℝ := fun q => w (clamp c q.1, q.2)
  have hw' : Continuous w' := hw.comp_continuous
    ((continuous_clamp c).comp continuous_fst |>.prodMk continuous_snd)
    (fun q => ⟨hcl q.1, trivial⟩)
  have hz : clamp c 0 = 0 := clamp_of_mem ⟨by linarith, hc0⟩
  obtain ⟨ε, hε, hpos⟩ := Tube.exists_strip_pos hL hw' (fun t s => hper _ (hcl t) s)
    (fun s => by simp only [w', hz]; exact h0 s)
  refine ⟨min ε c, lt_min hε (by positivity), (min_le_right _ _).trans (by linarith), ?_⟩
  intro q hq
  have h1 : q ∈ strip ε := ⟨⟨by linarith [hq.1.1, min_le_left ε c],
    by linarith [hq.1.2, min_le_left ε c]⟩, trivial⟩
  have h2 : clamp c q.1 = q.1 := clamp_of_mem ⟨by linarith [hq.1.1, min_le_right ε c],
    by linarith [hq.1.2, min_le_right ε c]⟩
  have := hpos q h1
  simpa only [w', h2] using this

/-- A continuous periodic positive function has a positive lower bound. -/
theorem exists_lower_bound (hL : 0 < L) {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f L) (hpos : ∀ x, 0 < f x) : ∃ k > 0, ∀ x, k ≤ f x := by
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_Icc (a := 0) (b := L)).exists_isMinOn
    (nonempty_Icc.mpr hL.le) hf.continuousOn
  refine ⟨f x₀, hpos x₀, fun x => ?_⟩
  have hmem : toIcoMod hL 0 x ∈ Icc 0 L := by
    have := toIcoMod_mem_Ico hL 0 x
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have e : f (toIcoMod hL 0 x) = f x := by
    rw [toIcoMod]
    exact hper.sub_zsmul_eq _
  rw [← e]
  exact hx₀ hmem

/-- **Smooth inverse in the first variable.** If `Θ` is smooth with `∂₁Θ ≠ 0` on `O` and `T`
inverts `t ↦ Θ (t, m)` from `O'` into `O`, then `T` is smooth on `O'`. -/
theorem contDiffOn_inv_fst {O O' : Set (ℝ × ℝ)} (hO : IsOpen O) (hO' : IsOpen O')
    {Θ : ℝ × ℝ → ℝ} (hΘ : ContDiffOn ℝ ∞ Θ O) (hd : ∀ x ∈ O, d₁ Θ x ≠ 0)
    {T : ℝ × ℝ → ℝ} (hT : ∀ y ∈ O', (T y, y.2) ∈ O ∧ Θ (T y, y.2) = y.1)
    (hleft : ∀ x ∈ O, (Θ x, x.2) ∈ O' → T (Θ x, x.2) = x.1) :
    ContDiffOn ℝ ∞ T O' := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  set a : ℝ × ℝ := (T y, y.2) with ha
  have haO : a ∈ O := (hT y hy).1
  set Φ : ℝ × ℝ → ℝ × ℝ := fun x => (Θ x, x.2) with hΦdef
  have hΦa : Φ a = y := Prod.ext (hT y hy).2 rfl
  have hΘa : ContDiffAt ℝ ∞ Θ a := hΘ.contDiffAt (hO.mem_nhds haO)
  have hΦc : ContDiffAt ℝ ∞ Φ a := hΘa.prodMk contDiffAt_snd
  have hΘf : HasFDerivAt Θ (fderiv ℝ Θ a) a := (hΘa.differentiableAt (by simp)).hasFDerivAt
  set D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (fderiv ℝ Θ a).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hD
  have hΦf : HasFDerivAt Φ D a := hΘf.prodMk hasFDerivAt_snd
  have hDinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).mpr fun v hv => ?_
    have h1 : fderiv ℝ Θ a v = 0 := (Prod.ext_iff.mp hv).1
    have h2 : v.2 = 0 := (Prod.ext_iff.mp hv).2
    rw [Tube.lin_expand, h2, zero_mul, add_zero] at h1
    have h1' : v.1 = 0 := (mul_eq_zero.mp h1).resolve_right (hd a haO)
    exact Prod.ext h1' h2
  have hDsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := (D : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))).mp hDinj
  set D' : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hDinj) (LinearMap.range_eq_top.mpr hDsurj) with hD'
  have hΦf' : HasFDerivAt Φ (D' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) a := by
    rw [hD', ContinuousLinearEquiv.coe_ofBijective]
    exact hΦf
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hstrict := hΦc.hasStrictFDerivAt hΦf' hn
  set g := hΦc.localInverse hΦf' hn with hg
  have hgs : ContDiffAt ℝ ∞ g (Φ a) := hΦc.to_localInverse hΦf' hn
  have hright : ∀ᶠ y in 𝓝 (Φ a), Φ (g y) = y := hstrict.eventually_right_inverse
  have hga : g (Φ a) = a := hΦc.localInverse_apply_image hΦf' hn
  have hgO : ∀ᶠ y in 𝓝 (Φ a), g y ∈ O :=
    hgs.continuousAt.preimage_mem_nhds (by rw [hga]; exact hO.mem_nhds haO)
  have hyO : ∀ᶠ y' in 𝓝 (Φ a), y' ∈ O' := by
    rw [hΦa]; exact hO'.mem_nhds hy
  have heq : (fun y => (g y).1) =ᶠ[𝓝 (Φ a)] T := by
    filter_upwards [hright, hgO, hyO] with y' h1 h2 h3
    have h1' : (Θ (g y'), (g y').2) = y' := h1
    have e1 : Θ (g y') = y'.1 := (Prod.ext_iff.mp h1').1
    have e2 : (g y').2 = y'.2 := (Prod.ext_iff.mp h1').2
    have hm : (Θ (g y'), (g y').2) ∈ O' := by rw [h1']; exact h3
    have := hleft (g y') h2 hm
    rw [h1'] at this
    exact this.symm
  have := (contDiffAt_fst.comp (Φ a) hgs).congr_of_eventuallyEq heq.symm
  rwa [hΦa] at this

/-! ### The transport problem -/

variable {U : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ}

noncomputable section

/-- `⟨∇ψ, ν⟩` at `X (t, s)`. -/
def gn (ψ : ℝ × ℝ → ℝ) (γ ν : ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ :=
  (ν q.2).1 * d₁ ψ (tube γ ν q) + (ν q.2).2 * d₂ ψ (tube γ ν q)

/-- `⟨∇ψ, X_s⟩` at `X (t, s)`. -/
def gt (ψ : ℝ × ℝ → ℝ) (γ ν : ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ :=
  (tangent γ ν q).1 * d₁ ψ (tube γ ν q) + (tangent γ ν q).2 * d₂ ψ (tube γ ν q)

/-- The slope `ds/dt` of the flow lines of `∇ψ` in normal coordinates. -/
def cc (ψ : ℝ × ℝ → ℝ) (γ ν : ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ :=
  gt ψ γ ν q / (weight γ ν q * gn ψ γ ν q)

/-- The right side `c_t + c_s v_t` of the differentiated transport equation. -/
def transportRHS (c : ℝ × ℝ → ℝ) (a : Args) : ℝ :=
  d₁ c (a.1.1, a.1.2 + a.2.1) + d₂ c (a.1.1, a.1.2 + a.2.1) * a.2.2.1.1

end

theorem fderiv_eq_coords (ψ : ℝ × ℝ → ℝ) (y v : ℝ × ℝ) :
    fderiv ℝ ψ y v = v.1 * d₁ ψ y + v.2 * d₂ ψ y :=
  Tube.lin_expand _ v

theorem gn_periodic (hc : NormalCurve L γ ν) (t s : ℝ) :
    gn ψ γ ν (t, s + L) = gn ψ γ ν (t, s) := by
  simp only [gn, tube_periodic hc, hc.normal_periodic s]

theorem gt_periodic (hc : NormalCurve L γ ν) (t s : ℝ) :
    gt ψ γ ν (t, s + L) = gt ψ γ ν (t, s) := by
  simp only [gt, tube_periodic hc, tangent_periodic hc]

theorem cc_periodic (hc : NormalCurve L γ ν) (t s : ℝ) :
    cc ψ γ ν (t, s + L) = cc ψ γ ν (t, s) := by
  simp only [cc, gn_periodic hc, gt_periodic hc, weight_periodic hc]

theorem fderiv_periodic {f : ℝ × ℝ → ℝ} (hf : ∀ t s, f (t, s + L) = f (t, s)) (t s : ℝ) :
    fderiv ℝ f (t, s + L) = fderiv ℝ f (t, s) := by
  have e : (fun x : ℝ × ℝ => f (x + (0, L))) = f := funext fun x => by
    obtain ⟨a, b⟩ := x
    simp only [Prod.mk_add_mk, add_zero]
    exact hf a b
  have : ((t, s + L) : ℝ × ℝ) = (t, s) + (0, L) := by simp
  rw [this, ← fderiv_comp_add_right, e]

theorem continuous_tube (hc : NormalCurve L γ ν) : Continuous (tube γ ν) :=
  continuous_iff_continuousAt.mpr fun q => (analyticAt_tube hc q).continuousAt

theorem tube_zero (s : ℝ) : tube γ ν (0, s) = γ s := by simp [tube]

/-- **A uniform strip** on which the normal coordinates stay in `U`, the weight and `⟨∇ψ, ν⟩` are
positive, and the coordinates are injective modulo the period. -/
theorem exists_setup (hc : NormalCurve L γ ν) (hU : IsOpen U) (sub : Set.range γ ⊆ U)
    (hψ : AnalyticOnNhd ℝ ψ U) (hn : ∀ s, 0 < fderiv ℝ ψ (γ s) (ν s)) :
    ∃ ε > 0, (∀ q ∈ strip ε, tube γ ν q ∈ U ∧ 0 < weight γ ν q ∧ 0 < gn ψ γ ν q) ∧
      ∀ q ∈ strip ε, ∀ q' ∈ strip ε, tube γ ν q = tube γ ν q' →
        q.1 = q'.1 ∧ ∃ k : ℤ, q.2 - q'.2 = k * L := by
  have hL := hc.period_pos
  have hX := continuous_tube hc
  -- inside `U`
  obtain ⟨ε₁, hε₁, h₁⟩ : ∃ ε > 0, ∀ q ∈ strip ε, tube γ ν q ∈ U := by
    by_cases hne : (Uᶜ).Nonempty
    · obtain ⟨ε, hε, h⟩ := Tube.exists_strip_pos hL
        (w := fun q => Metric.infDist (tube γ ν q) Uᶜ)
        ((Metric.continuous_infDist_pt _).comp hX)
        (fun t s => by simp only [tube_periodic hc])
        (fun s => by
          simp only [tube_zero]
          exact (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp
            (fun h => h (sub ⟨s, rfl⟩)))
      refine ⟨ε, hε, fun q hq => ?_⟩
      by_contra hq'
      have := Metric.infDist_zero_of_mem (s := Uᶜ) hq'
      exact (h q hq).ne' this
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
      exact ⟨1, one_pos, fun q _ => hne ▸ mem_univ _⟩
  -- positive weight
  obtain ⟨ε₂, hε₂, h₂⟩ := Tube.exists_strip_pos hL
    (continuous_iff_continuousAt.mpr fun q => (analyticAt_weight hc q).continuousAt)
    (fun t s => weight_periodic hc t s) (weight_pos0 hc)
  -- positive normal derivative
  have hgnc : ContinuousOn (gn ψ γ ν) (strip ε₁) := by
    intro q hq
    have hy := h₁ q hq
    have ha : AnalyticAt ℝ ψ (tube γ ν q) := hψ _ hy
    have h1 := (Tube.analyticAt_d₁ ha).continuousAt.comp (analyticAt_tube hc q).continuousAt
    have h2 := (Tube.analyticAt_d₂ ha).continuousAt.comp (analyticAt_tube hc q).continuousAt
    have hν : ContinuousAt (fun q : ℝ × ℝ => ν q.2) q :=
      (hc.normal_analytic q.2).continuousAt.comp continuous_snd.continuousAt
    exact ((((continuous_fst.continuousAt.comp hν).mul h1).add
      ((continuous_snd.continuousAt.comp hν).mul h2))).continuousWithinAt
  obtain ⟨ε₃, hε₃, -, h₃⟩ := exists_strip_pos' hL hε₁ hgnc
    (fun t _ s => gn_periodic hc t s)
    (fun s => by
      have := hn s
      rw [fderiv_eq_coords] at this
      simpa only [gn, tube_zero] using this)
  -- injectivity
  obtain ⟨ε₄, hε₄, h₄⟩ := Tube.exists_strip_injective hL hX (fun t s => tube_periodic hc t s)
    (fun s r h => hc.embedded s r (by simpa only [tube_zero] using h))
    (fun s => injOn_tube hc _ (weight_pos0 hc s))
  set ε := min (min ε₁ ε₂) (min ε₃ ε₄)
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
  have hsub : ∀ {e : ℝ}, ε ≤ e → ∀ q ∈ strip ε, q ∈ strip e := fun he q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩
  have e1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : ε ≤ ε₄ := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨ε, hε, fun q hq => ⟨h₁ q (hsub e1 q hq), h₂ q (hsub e2 q hq), h₃ q (hsub e3 q hq)⟩,
    fun q hq q' hq' h => h₄ q (hsub e4 q hq) q' (hsub e4 q' hq') h⟩

theorem analyticAt_cc (hc : NormalCurve L γ ν) (hψ : AnalyticOnNhd ℝ ψ U) {q : ℝ × ℝ}
    (hq : tube γ ν q ∈ U ∧ 0 < weight γ ν q ∧ 0 < gn ψ γ ν q) : AnalyticAt ℝ (cc ψ γ ν) q := by
  have ha : AnalyticAt ℝ ψ (tube γ ν q) := hψ _ hq.1
  have h1 : AnalyticAt ℝ (fun q => d₁ ψ (tube γ ν q)) q :=
    (Tube.analyticAt_d₁ ha).comp (analyticAt_tube hc q)
  have h2 : AnalyticAt ℝ (fun q => d₂ ψ (tube γ ν q)) q :=
    (Tube.analyticAt_d₂ ha).comp (analyticAt_tube hc q)
  have hν : AnalyticAt ℝ (fun q : ℝ × ℝ => ν q.2) q := (hc.normal_analytic q.2).comp analyticAt_snd
  have hν1 : AnalyticAt ℝ (fun q : ℝ × ℝ => (ν q.2).1) q :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hν
  have hν2 : AnalyticAt ℝ (fun q : ℝ × ℝ => (ν q.2).2) q :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hν
  have hT1 : AnalyticAt ℝ (fun q => (tangent γ ν q).1) q :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (analyticAt_tangent hc q)
  have hT2 : AnalyticAt ℝ (fun q => (tangent γ ν q).2) q :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (analyticAt_tangent hc q)
  have hgn : AnalyticAt ℝ (gn ψ γ ν) q := (hν1.mul h1).add (hν2.mul h2)
  have hgt : AnalyticAt ℝ (gt ψ γ ν) q := (hT1.mul h1).add (hT2.mul h2)
  exact hgt.div ((analyticAt_weight hc q).mul hgn) (mul_pos hq.2.1 hq.2.2).ne'

/-- **The flow lines by Cauchy–Kovalevskaya.** The graphs `s = m + v (t, m)` of the transport
solution are the flow lines of `∇ψ` in normal coordinates. -/
theorem exists_transport (hc : NormalCurve L γ ν) {ε : ℝ} (hε : 0 < ε)
    (hψ : AnalyticOnNhd ℝ ψ U)
    (hset : ∀ q ∈ strip ε, tube γ ν q ∈ U ∧ 0 < weight γ ν q ∧ 0 < gn ψ γ ν q) :
    ∃ δ > 0, δ ≤ ε ∧ ∃ v : ℝ × ℝ → ℝ, AnalyticOnNhd ℝ v (strip δ) ∧ PeriodicOnStrip L δ v ∧
      (∀ s, v (0, s) = 0) ∧ ∀ q ∈ strip δ, d₁ v q = cc ψ γ ν (q.1, q.2 + v q) := by
  set c := cc ψ γ ν with hcdef
  have hca : ∀ q ∈ strip ε, AnalyticAt ℝ c q := fun q hq => analyticAt_cc hc hψ (hset q hq)
  have h0 : ∀ s, ((0 : ℝ), s) ∈ strip ε := fun s => ⟨⟨by linarith, hε⟩, trivial⟩
  have data : Data L (transportRHS c) (fun _ => 0) (fun s => c (0, s)) :=
    { period_pos := hc.period_pos
      g_periodic := fun _ => rfl
      h_periodic := fun s => cc_periodic hc 0 s
      g_analytic := fun _ => analyticAt_const
      h_analytic := fun s =>
        (hca (0, s) (h0 s)).comp ((analyticAt_const (v := (0 : ℝ))).prod analyticAt_id)
      F_periodic := fun t s z p r => by
        simp only [transportRHS, d₁, d₂]
        rw [show s + L + z = (s + z) + L by ring, fderiv_periodic (cc_periodic hc)]
      F_analytic := fun s => by
        set jet := initialJet (fun _ => (0 : ℝ)) (fun s => c (0, s)) s
        have hp : AnalyticAt ℝ (fun a : Args => ((a.1.1, a.1.2 + a.2.1) : ℝ × ℝ)) jet :=
          (analyticAt_fst.comp analyticAt_fst).prod
            ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_fst.comp analyticAt_snd))
        have hπ : ((jet.1.1, jet.1.2 + jet.2.1) : ℝ × ℝ) = (0, s) := by
          simp [jet, initialJet]
        have hd1 : AnalyticAt ℝ (d₁ c) (jet.1.1, jet.1.2 + jet.2.1) := by
          rw [hπ]; exact Tube.analyticAt_d₁ (hca _ (h0 s))
        have hd2 : AnalyticAt ℝ (d₂ c) (jet.1.1, jet.1.2 + jet.2.1) := by
          rw [hπ]; exact Tube.analyticAt_d₂ (hca _ (h0 s))
        have hp3 : AnalyticAt ℝ (fun a : Args => a.2.2.1.1) jet :=
          analyticAt_fst.comp (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
        exact (AnalyticAt.comp (g := d₁ c)
          (f := fun a : Args => ((a.1.1, a.1.2 + a.2.1) : ℝ × ℝ)) hd1 hp).add
          ((AnalyticAt.comp (g := d₂ c)
            (f := fun a : Args => ((a.1.1, a.1.2 + a.2.1) : ℝ × ℝ)) hd2 hp).mul hp3) }
  obtain ⟨δ₀, v, sol, hper, -, -⟩ := QS.CauchyKovalevskaya data
  set δ := min δ₀ ε
  have hδ : 0 < δ := lt_min sol.width hε
  have hδ₀ : ∀ q ∈ strip δ, q ∈ strip δ₀ := fun q hq =>
    ⟨⟨by linarith [hq.1.1, min_le_left δ₀ ε], by linarith [hq.1.2, min_le_left δ₀ ε]⟩, trivial⟩
  have hδε : ∀ q ∈ strip δ, q ∈ strip ε := fun q hq =>
    ⟨⟨by linarith [hq.1.1, min_le_right δ₀ ε], by linarith [hq.1.2, min_le_right δ₀ ε]⟩, trivial⟩
  refine ⟨δ, hδ, min_le_right _ _, v, sol.analytic.mono fun q hq => hδ₀ q hq,
    fun t ht => hper t ⟨by linarith [ht.1, min_le_left δ₀ ε], by linarith [ht.2, min_le_left δ₀ ε]⟩,
    fun s => sol.value s, fun q hq => ?_⟩
  set s := q.2
  set E : ℝ → ℝ := fun t => d₁ v (t, s) - c (t, s + v (t, s)) with hE
  have hEd : ∀ t ∈ Ioo (-δ) δ, HasDerivAt E 0 t := fun t ht => by
    have hmem : ((t, s) : ℝ × ℝ) ∈ strip δ := ⟨ht, trivial⟩
    have hvt : AnalyticAt ℝ v (t, s) := sol.analytic _ (hδ₀ _ hmem)
    have hl : HasDerivAt (fun t : ℝ => ((t, s) : ℝ × ℝ)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
    have h1 : HasDerivAt (fun t => d₁ v (t, s)) (d₁ (d₁ v) (t, s)) t :=
      (Tube.analyticAt_d₁ hvt).differentiableAt.hasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ => ((t, s) : ℝ × ℝ)) t hl
    have hv1 : HasDerivAt (fun t => v (t, s)) (d₁ v (t, s)) t :=
      hvt.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((t, s) : ℝ × ℝ)) t hl
    have hP : HasDerivAt (fun t => ((t, s + v (t, s)) : ℝ × ℝ)) (1, d₁ v (t, s)) t :=
      (hasDerivAt_id t).prodMk (hv1.const_add s)
    have hPm : ((t, s + v (t, s)) : ℝ × ℝ) ∈ strip ε := hδε _ hmem
    have h2 := (hca _ hPm).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => ((t, s + v (t, s)) : ℝ × ℝ)) t hP
    rw [fderiv_eq_coords] at h2
    have heq : d₁ (d₁ v) (t, s) = transportRHS c (jet v (t, s)) := sol.equation _ (hδ₀ _ hmem)
    refine (h1.sub h2).congr_deriv ?_
    rw [heq]
    simp only [transportRHS, jet]
    ring
  have hconst := (isOpen_Ioo (a := -δ) (b := δ)).is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hEd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hEd t ht).deriv) (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨by linarith, hδ⟩) hq.1
  have hE0 : E 0 = 0 := by
    simp only [hE]
    rw [sol.velocity s, sol.value s, add_zero, sub_self]
  rw [hE0] at hconst
  have : E q.1 = 0 := hconst.symm
  simp only [hE] at this
  linarith

theorem contDiff_tube (hc : NormalCurve L γ ν) : ContDiff ℝ ∞ (tube γ ν) :=
  contDiff_iff_contDiffAt.mpr fun q => (analyticAt_tube hc q).contDiffAt

theorem isOpen_strip (δ : ℝ) : IsOpen (strip δ) := isOpen_Ioo.prod isOpen_univ

theorem strip_mono {δ δ' : ℝ} (h : δ ≤ δ') {q : ℝ × ℝ} (hq : q ∈ strip δ) : q ∈ strip δ' :=
  ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩

/-- **Normal-flow flux coordinates** around a closed regular level curve of an analytic function,
oriented by `⟨∇ψ, ν⟩ > 0`: the flow of `∇ψ/|∇ψ|²` from the curve for flux times in a small
interval. -/
theorem normalFlow (hc : NormalCurve L γ ν) (hU : IsOpen U) (sub : Set.range γ ⊆ U)
    (hψ : AnalyticOnNhd ℝ ψ U) (val : ∀ s, ψ (γ s) = 0)
    (hn : ∀ s, 0 < fderiv ℝ ψ (γ s) (ν s)) :
    ∃ δ > 0, ∃ Y : ℝ × ℝ → ℝ × ℝ,
      ContDiffOn ℝ ∞ Y (Set.Ioo (-δ) δ ×ˢ Set.univ) ∧
      Y '' (Set.Ioo (-δ) δ ×ˢ Set.univ) ⊆ U ∧ IsOpen (Y '' (Set.Ioo (-δ) δ ×ˢ Set.univ)) ∧
      (∀ m, fderiv ℝ Y (0, m) (0, 1) = deriv γ m) ∧
      (∀ r ∈ Set.Ioo (-δ) δ, ∀ m, ψ (Y (r, m)) = r) ∧ (∀ r m, Y (r, m + L) = Y (r, m)) ∧
      (∀ r ∈ Set.Ioo (-δ) δ, ∀ m m', Y (r, m) = Y (r, m') → ∃ i : ℤ, m - m' = (i : ℝ) * L) ∧
      (∀ r ∈ Set.Ioo (-δ) δ, ∀ m, fderiv ℝ Y (r, m) (0, 1) ≠ 0) ∧
      ∀ r ∈ Set.Ioo (-δ) δ, ∀ m, fderiv ℝ Y (r, m) (1, 0) =
        (d₁ ψ (Y (r, m)) ^ 2 + d₂ ψ (Y (r, m)) ^ 2)⁻¹ • (d₁ ψ (Y (r, m)), d₂ ψ (Y (r, m))) := by
  have hL := hc.period_pos
  obtain ⟨ε₁, hε₁, hset, hinjX⟩ := exists_setup hc hU sub hψ hn
  obtain ⟨ε₂, hε₂, hε₂₁, v, hva, hvper, hv0, hvt⟩ := exists_transport hc hε₁ hψ hset
  set c := cc ψ γ ν with hcdef
  set P : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + v q) with hPdef
  set uh : ℝ × ℝ → ℝ := fun q => ψ (tube γ ν (P q)) with huhdef
  set D : ℝ × ℝ → ℝ := fun q => gn ψ γ ν (P q) + c (P q) * gt ψ γ ν (P q) with hDdef
  have hPmem : ∀ q ∈ strip ε₂, P q ∈ strip ε₁ := fun q hq => ⟨(strip_mono hε₂₁ hq).1, trivial⟩
  have hDpos : ∀ q ∈ strip ε₂, 0 < D q := fun q hq => by
    obtain ⟨-, hw, hg⟩ := hset _ (hPmem q hq)
    have : 0 ≤ c (P q) * gt ψ γ ν (P q) := by
      simp only [hcdef, cc]
      rw [div_mul_eq_mul_div]
      exact div_nonneg (by nlinarith) (mul_pos hw hg).le
    simp only [hDdef]
    linarith
  have hvdiff : ∀ q ∈ strip ε₂, DifferentiableAt ℝ v q := fun q hq => (hva q hq).differentiableAt
  -- the flow lines in `t`
  have hXt : ∀ q ∈ strip ε₂, HasDerivAt (fun t => tube γ ν (P (t, q.2)))
      (ν (P q).2 + c (P q) • tangent γ ν (P q)) q.1 := fun q hq => by
    have hl : HasDerivAt (fun t : ℝ => ((t, q.2) : ℝ × ℝ)) (1, 0) q.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have hv1 : HasDerivAt (fun t => v (t, q.2)) (d₁ v q) q.1 :=
      (hvdiff q hq).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((t, q.2) : ℝ × ℝ)) q.1 hl
    have hPd : HasDerivAt (fun t => P (t, q.2)) (1, d₁ v q) q.1 :=
      (hasDerivAt_id _).prodMk (hv1.const_add _)
    have h := (analyticAt_tube hc (P q)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun t => P (t, q.2)) q.1 hPd
    rw [fderiv_tube hc, hvt q hq, one_smul] at h
    exact h
  have huht : ∀ q ∈ strip ε₂, HasDerivAt (fun t => uh (t, q.2)) (D q) q.1 := fun q hq => by
    have hψd := (hψ _ (hset _ (hPmem q hq)).1).differentiableAt.hasFDerivAt
    have h := hψd.comp_hasDerivAt (f := fun t => tube γ ν (P (t, q.2))) q.1 (hXt q hq)
    rw [map_add, map_smul, fderiv_eq_coords, fderiv_eq_coords, smul_eq_mul] at h
    exact h
  -- positivity of `1 + v_s`
  have hd2per : ∀ t ∈ Ioo (-ε₂) ε₂, ∀ s, d₂ v (t, s + L) = d₂ v (t, s) := fun t ht s => by
    rw [Tube.d₂_eq_deriv (hvdiff _ ⟨ht, trivial⟩), Tube.d₂_eq_deriv (hvdiff _ ⟨ht, trivial⟩)]
    simp only
    rw [← deriv_comp_add_const]
    congr 1
    exact funext fun x => hvper t ht x
  obtain ⟨ε₃, hε₃, hε₃₂, h1v⟩ := exists_strip_pos' hL hε₂ (w := fun q => 1 + d₂ v q)
    (fun q hq => (continuousAt_const.add
      (Tube.analyticAt_d₂ (hva q hq)).continuousAt).continuousWithinAt)
    (fun t ht s => by simp only [hd2per t ht s])
    (fun s => by
      have h0 : ((0 : ℝ), s) ∈ strip ε₂ := ⟨⟨by linarith, hε₂⟩, trivial⟩
      show 0 < 1 + d₂ v (0, s)
      rw [Tube.d₂_eq_deriv (hvdiff _ h0)]
      simp [hv0])
  have hs3 : ∀ {q : ℝ × ℝ}, q ∈ strip ε₃ → q ∈ strip ε₂ := fun hq => strip_mono hε₃₂ hq
  -- monotonicity of the flux along each flow line
  have hmono : ∀ m, StrictMonoOn (fun t => uh (t, m)) (Ioo (-ε₃) ε₃) := fun m =>
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (huht (t, m) (hs3 ⟨ht, trivial⟩)).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioo] at ht
        rw [(huht (t, m) (hs3 ⟨ht, trivial⟩)).deriv]
        exact hDpos _ (hs3 ⟨ht, trivial⟩))
  have huh0 : ∀ m, uh (0, m) = 0 := fun m => by
    simp only [huhdef, hPdef, hv0, add_zero, tube_zero, val]
  have huhper : ∀ t ∈ Ioo (-ε₂) ε₂, ∀ m, uh (t, m + L) = uh (t, m) := fun t ht m => by
    have e : v (t, m + L) = v (t, m) := hvper t ht m
    simp only [huhdef, hPdef]
    rw [e, show m + L + v (t, m) = (m + v (t, m)) + L by ring, tube_periodic hc]
  have hcont_m : ∀ t ∈ Ioo (-ε₂) ε₂, Continuous fun m => uh (t, m) := fun t ht =>
    continuous_iff_continuousAt.mpr fun m => by
      have hq : ((t, m) : ℝ × ℝ) ∈ strip ε₂ := ⟨ht, trivial⟩
      have hl : ContinuousAt (fun m : ℝ => ((t, m) : ℝ × ℝ)) m :=
        continuousAt_const.prodMk continuousAt_id
      have hP : ContinuousAt (fun m : ℝ => P (t, m)) m :=
        continuousAt_const.prodMk (continuousAt_id.add
          ((hva _ hq).continuousAt.comp (f := fun m : ℝ => ((t, m) : ℝ × ℝ)) hl))
      exact (hψ _ (hset _ (hPmem _ hq)).1).continuousAt.comp
        (f := fun m => tube γ ν (P (t, m)))
        ((continuous_tube hc).continuousAt.comp (f := fun m => P (t, m)) hP)
  set ε₄ := ε₃ / 2 with hε₄def
  have hε₄ : 0 < ε₄ := by positivity
  have hε₄₃ : ε₄ < ε₃ := by linarith
  have hp4 : ε₄ ∈ Ioo (-ε₃) ε₃ := ⟨by linarith, hε₄₃⟩
  have hm4 : -ε₄ ∈ Ioo (-ε₃) ε₃ := ⟨by linarith, by linarith⟩
  have h03 : (0 : ℝ) ∈ Ioo (-ε₃) ε₃ := ⟨by linarith, hε₃⟩
  have hI2 : ∀ {t : ℝ}, t ∈ Ioo (-ε₃) ε₃ → t ∈ Ioo (-ε₂) ε₂ := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨k₁, hk₁, hk₁b⟩ := exists_lower_bound hL (hcont_m ε₄ (hI2 hp4))
    (fun m => huhper ε₄ (hI2 hp4) m)
    (fun m => by rw [← huh0 m]; exact hmono m h03 hp4 hε₄)
  obtain ⟨k₂, hk₂, hk₂b⟩ := exists_lower_bound hL (hcont_m (-ε₄) (hI2 hm4)).neg
    (fun m => by
      show -uh (-ε₄, m + L) = -uh (-ε₄, m)
      rw [huhper (-ε₄) (hI2 hm4) m])
    (fun m => by
      have h := hmono m hm4 h03 (by linarith)
      have h' : uh (-ε₄, m) < uh (0, m) := h
      rw [huh0 m] at h'
      show 0 < -uh (-ε₄, m)
      linarith)
  set δ := min k₁ k₂ with hδdef
  have hδ : 0 < δ := lt_min hk₁ hk₂
  -- the inverse of the flux along the flow lines
  set T : ℝ × ℝ → ℝ := fun y =>
    Classical.epsilon fun t => t ∈ Ioo (-ε₄) ε₄ ∧ uh (t, y.2) = y.1 with hTdef
  have hI43 : ∀ {t : ℝ}, t ∈ Ioo (-ε₄) ε₄ → t ∈ Ioo (-ε₃) ε₃ := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hTspec : ∀ y ∈ strip δ, T y ∈ Ioo (-ε₄) ε₄ ∧ uh (T y, y.2) = y.1 := fun y hy => by
    apply Classical.epsilon_spec (p := fun t => t ∈ Ioo (-ε₄) ε₄ ∧ uh (t, y.2) = y.1)
    have hcont : ContinuousOn (fun t => uh (t, y.2)) (Icc (-ε₄) ε₄) := fun t ht =>
      (huht (t, y.2) (hs3 ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩)).continuousAt
        |>.continuousWithinAt
    have hlo : uh (-ε₄, y.2) < y.1 := by
      have h1 : k₂ ≤ -uh (-ε₄, y.2) := hk₂b y.2
      have h2 := hy.1.1
      have h3 := min_le_right k₁ k₂
      linarith
    have hhi : y.1 < uh (ε₄, y.2) := by
      have := hk₁b y.2
      have := hy.1.2
      have := min_le_left k₁ k₂
      linarith
    obtain ⟨t, ht, e⟩ := intermediate_value_Ioo (by linarith) hcont ⟨hlo, hhi⟩
    exact ⟨t, ht, e⟩
  have hTuniq : ∀ m, ∀ t ∈ Ioo (-ε₃) ε₃, ∀ t' ∈ Ioo (-ε₃) ε₃, uh (t, m) = uh (t', m) → t = t' :=
    fun m t ht t' ht' e => (hmono m).injOn ht ht' e
  have hstripδ : ∀ m, ((0 : ℝ), m) ∈ strip δ := fun m => ⟨⟨by linarith, hδ⟩, trivial⟩
  have hT0 : ∀ m, T (0, m) = 0 := fun m => by
    obtain ⟨h1, h2⟩ := hTspec _ (hstripδ m)
    exact hTuniq m _ (hI43 h1) 0 h03 (by rw [h2, huh0])
  have hTper : ∀ r m, T (r, m + L) = T (r, m) := fun r m => by
    simp only [hTdef]
    congr 1
    funext t
    apply propext
    constructor
    · rintro ⟨ht, e⟩
      exact ⟨ht, by rw [← huhper t (hI2 (hI43 ht)) m]; exact e⟩
    · rintro ⟨ht, e⟩
      exact ⟨ht, by rw [huhper t (hI2 (hI43 ht)) m]; exact e⟩
  -- smoothness of the inverse
  have hPs : ContDiffOn ℝ ∞ P (strip ε₂) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add hva.contDiffOn_of_completeSpace)
  have huhs : ContDiffOn ℝ ∞ uh (strip ε₂) :=
    hψ.contDiffOn_of_completeSpace.comp ((contDiff_tube hc).comp_contDiffOn hPs)
      (fun q hq => (hset _ (hPmem q hq)).1)
  have hd1uh : ∀ x ∈ strip ε₂, d₁ uh x = D x := fun x hx => by
    rw [Tube.d₁_eq_deriv ((huhs.contDiffAt ((isOpen_strip _).mem_nhds hx)).differentiableAt
      (by simp))]
    exact (huht x hx).deriv
  have hTs : ContDiffOn ℝ ∞ T (strip δ) := by
    refine contDiffOn_inv_fst (isOpen_strip ε₃) (isOpen_strip δ) (huhs.mono fun q hq => hs3 hq)
      (fun x hx => by rw [hd1uh x (hs3 hx)]; exact (hDpos x (hs3 hx)).ne')
      (fun y hy => ⟨⟨hI43 (hTspec y hy).1, trivial⟩, (hTspec y hy).2⟩) ?_
    intro x hx hm
    obtain ⟨h1, h2⟩ := hTspec _ hm
    exact hTuniq x.2 _ (hI43 h1) x.1 hx.1 h2
  -- the flux coordinates
  set τ : ℝ × ℝ → ℝ := fun y => clamp ε₄ (T y) with hτdef
  set Y : ℝ × ℝ → ℝ × ℝ := fun y => tube γ ν (P (τ y, y.2)) with hYdef
  have hτ : ∀ y ∈ strip δ, τ y = T y := fun y hy =>
    clamp_of_mem ⟨(hTspec y hy).1.1.le, (hTspec y hy).1.2.le⟩
  have hτI : ∀ y, τ y ∈ Ioo (-ε₂) ε₂ := fun y => by
    have := clamp_mem hε₄.le (T y)
    exact hI2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have hQ3 : ∀ y ∈ strip δ, ((T y, y.2) : ℝ × ℝ) ∈ strip ε₃ := fun y hy =>
    ⟨hI43 (hTspec y hy).1, trivial⟩
  have hYeq : ∀ y ∈ strip δ, Y y = tube γ ν (P (T y, y.2)) := fun y hy => by
    simp only [hYdef, hτ y hy]
  have hYs : ContDiffOn ℝ ∞ Y (strip δ) := by
    have h1 : ContDiffOn ℝ ∞ (fun y => tube γ ν (P (T y, y.2))) (strip δ) :=
      (contDiff_tube hc).comp_contDiffOn (hPs.comp (hTs.prodMk contDiffOn_snd)
        (fun y hy => hs3 (hQ3 y hy)))
    exact h1.congr fun y hy => hYeq y hy
  have hYdiff : ∀ y ∈ strip δ, DifferentiableAt ℝ Y y := fun y hy =>
    (hYs.contDiffAt ((isOpen_strip δ).mem_nhds hy)).differentiableAt (by simp)
  have hTdiff : ∀ y ∈ strip δ, DifferentiableAt ℝ T y := fun y hy =>
    (hTs.contDiffAt ((isOpen_strip δ).mem_nhds hy)).differentiableAt (by simp)
  have hYU : ∀ y ∈ strip δ, Y y ∈ U := fun y hy => by
    rw [hYeq y hy]; exact (hset _ (hPmem _ (hs3 (hQ3 y hy)))).1
  have hlevel : ∀ y ∈ strip δ, ψ (Y y) = y.1 := fun y hy => by
    rw [hYeq y hy]; exact (hTspec y hy).2
  -- the derivatives
  have hder : ∀ y ∈ strip δ,
      fderiv ℝ Y y (1, 0) = (d₁ ψ (Y y) ^ 2 + d₂ ψ (Y y) ^ 2)⁻¹ • (d₁ ψ (Y y), d₂ ψ (Y y)) ∧
      fderiv ℝ Y y (0, 1) ≠ 0 ∧ fderiv ℝ ψ (Y y) (fderiv ℝ Y y (1, 0)) = 1 ∧
      fderiv ℝ ψ (Y y) (fderiv ℝ Y y (0, 1)) = 0 := by
    rintro ⟨r, m⟩ hy
    have hQ := hQ3 _ hy
    have hQ2 := hs3 hQ
    set Q : ℝ × ℝ := (T (r, m), m) with hQdef
    obtain ⟨-, hω, hgn⟩ := hset _ (hPmem _ hQ2)
    have hψX : HasFDerivAt ψ (fderiv ℝ ψ (Y (r, m))) (Y (r, m)) :=
      (hψ _ (hYU _ hy)).differentiableAt.hasFDerivAt
    -- along `r`
    have hTr : HasDerivAt (fun r' => T (r', m)) (fderiv ℝ T (r, m) (1, 0)) r :=
      (hTdiff _ hy).hasFDerivAt.comp_hasDerivAt (f := fun r' : ℝ => ((r', m) : ℝ × ℝ)) r
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r m))
    have hXQ := hXt Q hQ2
    have hcomp := HasDerivAt.scomp (x := r) hXQ hTr
    have hYr : HasDerivAt (fun r' => Y (r', m))
        (fderiv ℝ T (r, m) (1, 0) • (ν (P Q).2 + c (P Q) • tangent γ ν (P Q))) r := by
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hy.1] with r' hr'
      exact hYeq (r', m) ⟨hr', trivial⟩
    have hYr' := Tube.fderiv_apply_e₁ (hYdiff _ hy) hYr
    -- along `m`
    have hTm : HasDerivAt (fun m' => T (r, m')) (fderiv ℝ T (r, m) (0, 1)) m :=
      (hTdiff _ hy).hasFDerivAt.comp_hasDerivAt (f := fun m' : ℝ => ((r, m') : ℝ × ℝ)) m
        ((hasDerivAt_const m r).prodMk (hasDerivAt_id m))
    set Tm := fderiv ℝ T (r, m) (0, 1)
    have hQm : HasDerivAt (fun m' => ((T (r, m'), m') : ℝ × ℝ)) (Tm, 1) m :=
      hTm.prodMk (hasDerivAt_id m)
    have hvQ := (hvdiff Q hQ2).hasFDerivAt.comp_hasDerivAt
      (f := fun m' => ((T (r, m'), m') : ℝ × ℝ)) m hQm
    have hPm : HasDerivAt (fun m' => P (T (r, m'), m')) (Tm, 1 + fderiv ℝ v Q (Tm, 1)) m :=
      hTm.prodMk ((hasDerivAt_id m).add hvQ)
    have hXm := (analyticAt_tube hc (P Q)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun m' => P (T (r, m'), m')) m hPm
    rw [fderiv_tube hc] at hXm
    have hfun : (fun m' => Y (r, m')) = fun m' => tube γ ν (P (T (r, m'), m')) :=
      funext fun m' => hYeq (r, m') ⟨hy.1, trivial⟩
    have hYm' : fderiv ℝ Y (r, m) (0, 1) =
        Tm • ν (P Q).2 + (1 + fderiv ℝ v Q (Tm, 1)) • tangent γ ν (P Q) :=
      Tube.fderiv_apply_e₂ (hYdiff _ hy) (by rw [hfun]; exact hXm)
    -- level derivatives
    have hl1 : fderiv ℝ ψ (Y (r, m)) (fderiv ℝ Y (r, m) (1, 0)) = 1 := by
      rw [hYr']
      have h := hψX.comp_hasDerivAt (f := fun r' => Y (r', m)) r hYr
      have h' : HasDerivAt (fun r' => ψ (Y (r', m))) 1 r := by
        refine (hasDerivAt_id r).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hy.1] with r' hr'
        exact hlevel (r', m) ⟨hr', trivial⟩
      exact h.unique h'
    have hl2 : fderiv ℝ ψ (Y (r, m)) (fderiv ℝ Y (r, m) (0, 1)) = 0 := by
      have h := hψX.comp_hasDerivAt (f := fun m' => Y (r, m')) m
        ((hYdiff _ hy).hasFDerivAt.comp_hasDerivAt (f := fun m' : ℝ => ((r, m') : ℝ × ℝ)) m
          ((hasDerivAt_const m r).prodMk (hasDerivAt_id m)))
      have h' : HasDerivAt (fun m' => ψ (Y (r, m'))) 0 m := by
        have e : (fun m' => ψ (Y (r, m'))) = fun _ => r :=
          funext fun m' => hlevel (r, m') ⟨hy.1, trivial⟩
        rw [e]; exact hasDerivAt_const m r
      exact h.unique h'
    refine ⟨?_, ?_, hl1, hl2⟩
    · -- the flow direction
      have hYe : Y (r, m) = tube γ ν (P Q) := hYeq _ hy
      have hl := hl1
      rw [hYr', fderiv_eq_coords] at hl
      rw [hYr', hYe]
      rw [hYe] at hl
      have hU1 : (ν (P Q).2).1 ^ 2 + (ν (P Q).2).2 ^ 2 = 1 := hc.unit _
      have hO := tangent_normal hc (P Q)
      obtain ⟨e1, e2⟩ := Tube.frame_decomp hU1 hO (d₁ ψ (tube γ ν (P Q))) (d₂ ψ (tube γ ν (P Q)))
      simp only [hcdef, cc, gt, gn, weight, lengthSq] at hl hω hgn ⊢
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hl ⊢
      set n1 := (ν (P Q).2).1
      set n2 := (ν (P Q).2).2
      set t1 := (tangent γ ν (P Q)).1
      set t2 := (tangent γ ν (P Q)).2
      set g1 := d₁ ψ (tube γ ν (P Q))
      set g2 := d₂ ψ (tube γ ν (P Q))
      set Tr := fderiv ℝ T (r, m) (1, 0)
      set G := n1 * g1 + n2 * g2 with hGdef
      set w0 := t1 ^ 2 + t2 ^ 2 with hw0def
      set K := t1 * g1 + t2 * g2 with hKdef
      have hω' : w0 ≠ 0 := hω.ne'
      have hgn' : G ≠ 0 := hgn.ne'
      have e1' : w0 * g1 = w0 * G * n1 + K * t1 := by
        rw [hGdef, hKdef]; linear_combination e1
      have e2' : w0 * g2 = w0 * G * n2 + K * t2 := by
        rw [hGdef, hKdef]; linear_combination e2
      have hw1 : n1 + K / (w0 * G) * t1 = g1 / G := by
        field_simp
        linear_combination (-1 : ℝ) * e1'
      have hw2 : n2 + K / (w0 * G) * t2 = g2 / G := by
        field_simp
        linear_combination (-1 : ℝ) * e2'
      rw [hw1, hw2] at hl
      have hG : Tr * (g1 ^ 2 + g2 ^ 2) = G := by
        field_simp at hl
        linear_combination hl
      have hG0 : g1 ^ 2 + g2 ^ 2 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hG; linarith
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        rw [hw1]
        field_simp
        linear_combination g1 * hG
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        rw [hw2]
        field_simp
        linear_combination g2 * hG
    · -- immersion
      intro h0
      rw [hYm', fderiv_eq_coords] at h0
      have hU1 : (ν (P Q).2).1 ^ 2 + (ν (P Q).2).2 ^ 2 = 1 := hc.unit _
      have hO := tangent_normal hc (P Q)
      have hB := h1v Q hQ
      have c1 := congrArg Prod.fst h0
      have c2 := congrArg Prod.snd h0
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero] at c1 c2
      simp only [weight, lengthSq] at hω
      have hTm0 : Tm = 0 := by
        linear_combination (ν (P Q).2).1 * c1 + (ν (P Q).2).2 * c2 - Tm * hU1 -
          (1 + (Tm * d₁ v Q + 1 * d₂ v Q)) * hO
      rw [hTm0] at c1 c2
      have hB' : 0 < 1 + (0 * d₁ v Q + 1 * d₂ v Q) := by simpa using hB
      have : (1 + (0 * d₁ v Q + 1 * d₂ v Q)) ^ 2 *
          ((tangent γ ν (P Q)).1 ^ 2 + (tangent γ ν (P Q)).2 ^ 2) = 0 := by
        linear_combination (1 + (0 * d₁ v Q + 1 * d₂ v Q)) * (tangent γ ν (P Q)).1 * c1 +
          (1 + (0 * d₁ v Q + 1 * d₂ v Q)) * (tangent γ ν (P Q)).2 * c2
      have : 0 < (1 + (0 * d₁ v Q + 1 * d₂ v Q)) ^ 2 *
          ((tangent γ ν (P Q)).1 ^ 2 + (tangent γ ν (P Q)).2 ^ 2) := by positivity
      linarith
  have hτ0 : ∀ m', τ (0, m') = 0 := fun m' => by
    show clamp ε₄ (T (0, m')) = 0
    rw [hT0]
    exact clamp_of_mem ⟨by linarith, by linarith⟩
  refine ⟨δ, hδ, Y, hYs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hYU y hy
  · -- the image is open: `Y` is a local diffeomorphism
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨-, hm, hl1, hl2⟩ := hder y hy
    have hcd : ContDiffAt ℝ ∞ Y y := hYs.contDiffAt ((isOpen_strip δ).mem_nhds hy)
    set Dm := fderiv ℝ Y y with hDm
    have hinj : Function.Injective Dm := by
      refine (injective_iff_map_eq_zero Dm).mpr fun w hw => ?_
      rw [Tube.vec_expand Dm w] at hw
      have h1 := congrArg (fderiv ℝ ψ (Y y)) hw
      rw [map_add, map_smul, map_smul, hl1, hl2, map_zero, smul_eq_mul, smul_eq_mul, mul_one,
        mul_zero, add_zero] at h1
      rw [h1, zero_smul, zero_add] at hw
      have h2 : w.2 = 0 := (smul_eq_zero.mp hw).resolve_right hm
      exact Prod.ext h1 h2
    have hsurj : Function.Surjective Dm :=
      (LinearMap.injective_iff_surjective (f := (Dm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))).mp hinj
    set E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofBijective Dm
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj) with hE
    have hf' : HasFDerivAt Y (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) y := by
      rw [hE, ContinuousLinearEquiv.coe_ofBijective]
      exact (hcd.differentiableAt (by simp)).hasFDerivAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hs := hcd.hasStrictFDerivAt hf' hn
    rw [← hs.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map ((isOpen_strip δ).mem_nhds hy)
  · -- the initial curve
    intro m
    have hY0 : (fun m' => Y ((((0 : ℝ), m) : ℝ × ℝ).1, m')) = γ := funext fun m' => by
      show tube γ ν (P (τ (0, m'), m')) = γ m'
      rw [hτ0]
      simp only [hPdef, hv0, add_zero, tube_zero]
    exact Tube.fderiv_apply_e₂ (hYdiff _ (hstripδ m)) (by rw [hY0]; exact hasDerivAt_γ hc m)
  · intro r hr m
    exact hlevel (r, m) ⟨hr, trivial⟩
  · -- periodicity
    intro r m
    have e1 : τ (r, m + L) = τ (r, m) := by
      show clamp ε₄ (T (r, m + L)) = clamp ε₄ (T (r, m))
      rw [hTper]
    show tube γ ν (P (τ (r, m + L), m + L)) = tube γ ν (P (τ (r, m), m))
    rw [e1]
    have e2 : v (τ (r, m), m + L) = v (τ (r, m), m) := hvper _ (hτI _) m
    simp only [hPdef]
    rw [e2, show m + L + v (τ (r, m), m) = (m + v (τ (r, m), m)) + L by ring, tube_periodic hc]
  · -- embedding modulo the period
    intro r hr m m' h
    have hy : ((r, m) : ℝ × ℝ) ∈ strip δ := ⟨hr, trivial⟩
    have hy' : ((r, m') : ℝ × ℝ) ∈ strip δ := ⟨hr, trivial⟩
    rw [hYeq _ hy, hYeq _ hy'] at h
    obtain ⟨e1, k, e2⟩ := hinjX _ (hPmem _ (hs3 (hQ3 _ hy))) _ (hPmem _ (hs3 (hQ3 _ hy'))) h
    simp only [hPdef] at e1 e2
    have ht : T (r, m) ∈ Ioo (-ε₃) ε₃ := hI43 (hTspec _ hy).1
    rw [← e1] at e2
    set t := T (r, m)
    have hfd : ∀ s, HasDerivAt (fun s => s + v (t, s)) (1 + d₂ v (t, s)) s := fun s =>
      (hasDerivAt_id s).add ((hvdiff _ (hs3 ⟨ht, trivial⟩)).hasFDerivAt.comp_hasDerivAt
        (f := fun s : ℝ => ((t, s) : ℝ × ℝ)) s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s)))
    have hf : StrictMono fun s => s + v (t, s) :=
      strictMono_of_hasDerivAt_pos hfd (fun s => h1v (t, s) ⟨ht, trivial⟩)
    have hk : v (t, m' + k * L) = v (t, m') := (hvper t (hI2 ht)).int_mul k m'
    have e3 : (fun s => s + v (t, s)) m = (fun s => s + v (t, s)) (m' + k * L) := by
      show m + v (t, m) = m' + k * L + v (t, m' + k * L)
      rw [hk]
      linarith
    have := hf.injective e3
    exact ⟨k, by linarith⟩
  · intro r hr m
    exact (hder (r, m) ⟨hr, trivial⟩).2.1
  · intro r hr m
    exact (hder (r, m) ⟨hr, trivial⟩).1



end QS.UnitShell.Flow
