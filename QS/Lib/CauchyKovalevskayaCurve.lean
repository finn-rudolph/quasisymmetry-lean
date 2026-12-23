module

public import QS.Lib.CauchyKovalevskaya
import QS.Lib.CauchyKovalevskayaTube
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Analytic.Constructions

/-! Reduction of Δψ = H(y,ψ,∇ψ) along an embedded analytic plane curve to the periodic
normal form. All Euclidean dot products and squared lengths are written in coordinates. -/

@[expose] public section

namespace QS.CK

open Filter Topology

noncomputable section

/-- Position, value and Cartesian gradient. -/
abbrev PlaneArgs := (ℝ × ℝ) × ℝ × (ℝ × ℝ)

def lengthSq (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- A regular closed analytic curve with a chosen analytic unit normal. -/
structure NormalCurve (L : ℝ) (γ ν : ℝ → ℝ × ℝ) : Prop where
  period_pos : 0 < L
  periodic : Function.Periodic γ L
  analytic : ∀ s, AnalyticAt ℝ γ s
  regular : ∀ s, 0 < lengthSq (deriv γ s)
  embedded : ∀ s r, γ s = γ r → ∃ k : ℤ, s - r = (k : ℝ) * L
  normal_periodic : Function.Periodic ν L
  normal_analytic : ∀ s, AnalyticAt ℝ ν s
  unit : ∀ s, lengthSq (ν s) = 1
  orthogonal : ∀ s, (deriv γ s).1 * (ν s).1 + (deriv γ s).2 * (ν s).2 = 0

/-- Normal displacement t at parameter s. -/
def tube (γ ν : ℝ → ℝ × ℝ) (q : ℝ × ℝ) := γ q.2 + q.1 • ν q.2

/-- Tangent vector Xₛ at fixed t for X = tube γ ν. -/
def tangent (γ ν : ℝ → ℝ × ℝ) (q : ℝ × ℝ) := deriv γ q.2 + q.1 • deriv ν q.2

/-- The diagonal metric coefficient w = Xₛ · Xₛ. -/
def weight (γ ν : ℝ → ℝ × ℝ) (q : ℝ × ℝ) := lengthSq (tangent γ ν q)

/-- Right side for uₜₜ, where u = ψ ∘ X. In the metric diag(1,w) the Laplacian is
uₜₜ + wₜ uₜ/(2w) + uₛₛ/w − wₛ uₛ/(2w²). -/
def normalRHS (γ ν : ℝ → ℝ × ℝ) (H : PlaneArgs → ℝ) (a : Args) : ℝ :=
  let q := a.1
  let w := weight γ ν
  let p := a.2.2.1
  let grad := p.1 • ν q.2 + (p.2 / w q) • tangent γ ν q
  H (tube γ ν q, a.2.1, grad) - d₁ w q * p.1 / (2 * w q) - a.2.2.2.2 / w q +
    d₂ w q * p.2 / (2 * w q ^ 2)

/-- Analytic data on the curve. Only the resulting initial Cartesian jets enter H. -/
structure CurveData (L : ℝ) (γ ν : ℝ → ℝ × ℝ) (H : PlaneArgs → ℝ) (g h : ℝ → ℝ) : Prop where
  curve : NormalCurve L γ ν
  g_periodic : Function.Periodic g L
  h_periodic : Function.Periodic h L
  g_analytic : ∀ s, AnalyticAt ℝ g s
  h_analytic : ∀ s, AnalyticAt ℝ h s
  H_analytic : ∀ s, AnalyticAt ℝ H (γ s, g s,
    h s • ν s + (deriv g s / lengthSq (deriv γ s)) • deriv γ s)

/-- Cartesian problem on an open neighbourhood of the whole curve. -/
structure CurveSolution (γ ν : ℝ → ℝ × ℝ) (H : PlaneArgs → ℝ) (g h : ℝ → ℝ)
    (U : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ) : Prop where
  isOpen : IsOpen U
  contains : Set.range γ ⊆ U
  analytic : AnalyticOnNhd ℝ ψ U
  equation : ∀ y ∈ U, d₁ (d₁ ψ) y + d₂ (d₂ ψ) y = H (y, ψ y, (d₁ ψ y, d₂ ψ y))
  value : ∀ s, ψ (γ s) = g s
  normal : ∀ s, fderiv ℝ ψ (γ s) (ν s) = h s

/-- For comparison with a solution constructed only along an open arc. -/
def CurveSolutionAt (γ ν : ℝ → ℝ × ℝ) (H : PlaneArgs → ℝ) (g h : ℝ → ℝ)
    (s : ℝ) (φ : ℝ × ℝ → ℝ) : Prop :=
  AnalyticAt ℝ φ (γ s) ∧
  (∀ᶠ y in 𝓝 (γ s), d₁ (d₁ φ) y + d₂ (d₂ φ) y = H (y, φ y, (d₁ φ y, d₂ φ y))) ∧
  ∀ᶠ r in 𝓝 s, φ (γ r) = g r ∧ fderiv ℝ φ (γ r) (ν r) = h r

/-- Second derivative Xₛₛ of X = tube γ ν. -/
private def curvature (γ ν : ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  deriv (deriv γ) q.2 + q.1 • deriv (deriv ν) q.2

end

/-! Lemmas for `normalCoordinates`. -/

namespace NormalCurve

variable {L : ℝ} {γ ν : ℝ → ℝ × ℝ}

private theorem hasDerivAt_γ (hc : NormalCurve L γ ν) (s : ℝ) : HasDerivAt γ (deriv γ s) s :=
  (hc.analytic s).differentiableAt.hasDerivAt

private theorem hasDerivAt_dγ (hc : NormalCurve L γ ν) (s : ℝ) :
    HasDerivAt (deriv γ) (deriv (deriv γ) s) s :=
  (hc.analytic s).deriv.differentiableAt.hasDerivAt

private theorem hasDerivAt_ν (hc : NormalCurve L γ ν) (s : ℝ) : HasDerivAt ν (deriv ν s) s :=
  (hc.normal_analytic s).differentiableAt.hasDerivAt

private theorem hasDerivAt_dν (hc : NormalCurve L γ ν) (s : ℝ) :
    HasDerivAt (deriv ν) (deriv (deriv ν) s) s :=
  (hc.normal_analytic s).deriv.differentiableAt.hasDerivAt

private theorem normal_deriv (hc : NormalCurve L γ ν) (s : ℝ) :
    (ν s).1 * (deriv ν s).1 + (ν s).2 * (deriv ν s).2 = 0 := by
  have h := ((Tube.hasDerivAt_fst' (hc.hasDerivAt_ν s)).pow 2).add
    ((Tube.hasDerivAt_snd' (hc.hasDerivAt_ν s)).pow 2)
  have h0 : HasDerivAt (fun s => (ν s).1 ^ 2 + (ν s).2 ^ 2) 0 s := by
    have : (fun s => (ν s).1 ^ 2 + (ν s).2 ^ 2) = fun _ => (1 : ℝ) := funext hc.unit
    rw [this]; exact hasDerivAt_const _ _
  have := h.unique h0
  norm_num at this
  linear_combination this / 2

private theorem tangent_normal (hc : NormalCurve L γ ν) (q : ℝ × ℝ) :
    (tangent γ ν q).1 * (ν q.2).1 + (tangent γ ν q).2 * (ν q.2).2 = 0 := by
  have h1 := hc.orthogonal q.2
  have h2 := hc.normal_deriv q.2
  simp only [tangent, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination h1 + q.1 * h2

private theorem tube_t (t s : ℝ) : HasDerivAt (fun t => tube γ ν (t, s)) (ν s) t := by
  have := ((hasDerivAt_id t).smul_const (ν s)).const_add (γ s)
  simpa [tube] using this

private theorem tube_s (hc : NormalCurve L γ ν) (t s : ℝ) :
    HasDerivAt (fun s => tube γ ν (t, s)) (tangent γ ν (t, s)) s := by
  exact (hc.hasDerivAt_γ s).add ((hc.hasDerivAt_ν s).const_smul t)

private theorem tangent_t (t s : ℝ) : HasDerivAt (fun t => tangent γ ν (t, s)) (deriv ν s) t := by
  have := ((hasDerivAt_id t).smul_const (deriv ν s)).const_add (deriv γ s)
  simpa [tangent] using this

private theorem tangent_s (hc : NormalCurve L γ ν) (t s : ℝ) :
    HasDerivAt (fun s => tangent γ ν (t, s)) (curvature γ ν (t, s)) s := by
  exact (hc.hasDerivAt_dγ s).add ((hc.hasDerivAt_dν s).const_smul t)

private theorem curvature_normal (hc : NormalCurve L γ ν) (q : ℝ × ℝ) :
    (curvature γ ν q).1 * (ν q.2).1 + (curvature γ ν q).2 * (ν q.2).2 +
      ((tangent γ ν q).1 * (deriv ν q.2).1 + (tangent γ ν q).2 * (deriv ν q.2).2) = 0 := by
  obtain ⟨t, s⟩ := q
  have hT := hc.tangent_s t s
  have hn := hc.hasDerivAt_ν s
  have h := ((Tube.hasDerivAt_fst' hT).mul (Tube.hasDerivAt_fst' hn)).add
    ((Tube.hasDerivAt_snd' hT).mul (Tube.hasDerivAt_snd' hn))
  have h0 : HasDerivAt
      (fun s => (tangent γ ν (t, s)).1 * (ν s).1 + (tangent γ ν (t, s)).2 * (ν s).2) 0 s := by
    have : (fun s => (tangent γ ν (t, s)).1 * (ν s).1 + (tangent γ ν (t, s)).2 * (ν s).2) =
        fun _ => (0 : ℝ) := funext fun s => hc.tangent_normal (t, s)
    rw [this]; exact hasDerivAt_const _ _
  have := h.unique h0
  linear_combination this

private theorem analyticAt_tube (hc : NormalCurve L γ ν) (q : ℝ × ℝ) : AnalyticAt ℝ (tube γ ν) q := by
  have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ => γ q.2) q := (hc.analytic q.2).comp analyticAt_snd
  have h2 : AnalyticAt ℝ (fun q : ℝ × ℝ => ν q.2) q :=
    (hc.normal_analytic q.2).comp analyticAt_snd
  exact h1.add ((analyticAt_fst).smul h2)

private theorem analyticAt_tangent (hc : NormalCurve L γ ν) (q : ℝ × ℝ) :
    AnalyticAt ℝ (tangent γ ν) q := by
  have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ => deriv γ q.2) q :=
    (hc.analytic q.2).deriv.comp analyticAt_snd
  have h2 : AnalyticAt ℝ (fun q : ℝ × ℝ => deriv ν q.2) q :=
    (hc.normal_analytic q.2).deriv.comp analyticAt_snd
  exact h1.add ((analyticAt_fst).smul h2)

private theorem analyticAt_weight (hc : NormalCurve L γ ν) (q : ℝ × ℝ) :
    AnalyticAt ℝ (weight γ ν) q := by
  have hT := hc.analyticAt_tangent q
  have h1 : AnalyticAt ℝ (fun q => (tangent γ ν q).1) q :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hT
  have h2 : AnalyticAt ℝ (fun q => (tangent γ ν q).2) q :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hT
  exact (h1.pow 2).add (h2.pow 2)

private theorem weight_d₁ (hc : NormalCurve L γ ν) (q : ℝ × ℝ) :
    d₁ (weight γ ν) q = 2 * ((tangent γ ν q).1 * (deriv ν q.2).1 +
      (tangent γ ν q).2 * (deriv ν q.2).2) := by
  obtain ⟨t, s⟩ := q
  rw [Tube.d₁_eq_deriv (hc.analyticAt_weight _).differentiableAt]
  have hT := tangent_t (γ := γ) (ν := ν) t s
  have h := ((Tube.hasDerivAt_fst' hT).pow 2).add ((Tube.hasDerivAt_snd' hT).pow 2)
  refine h.deriv.trans ?_
  push_cast; ring

private theorem weight_d₂ (hc : NormalCurve L γ ν) (q : ℝ × ℝ) :
    d₂ (weight γ ν) q = 2 * ((tangent γ ν q).1 * (curvature γ ν q).1 +
      (tangent γ ν q).2 * (curvature γ ν q).2) := by
  obtain ⟨t, s⟩ := q
  rw [Tube.d₂_eq_deriv (hc.analyticAt_weight _).differentiableAt]
  have hT := hc.tangent_s t s
  have h := ((Tube.hasDerivAt_fst' hT).pow 2).add ((Tube.hasDerivAt_snd' hT).pow 2)
  refine h.deriv.trans ?_
  push_cast; ring

private theorem weight_pos0 (hc : NormalCurve L γ ν) (s : ℝ) : 0 < weight γ ν (0, s) := by
  simpa [weight, tangent] using hc.regular s

private theorem deriv_periodic {f : ℝ → ℝ × ℝ} (hf : Function.Periodic f L) (s : ℝ) :
    deriv f (s + L) = deriv f s := by
  rw [← deriv_comp_add_const, show (fun x => f (x + L)) = f from funext hf]

private theorem tube_periodic (hc : NormalCurve L γ ν) (t s : ℝ) :
    tube γ ν (t, s + L) = tube γ ν (t, s) := by
  simp only [tube, hc.periodic s, hc.normal_periodic s]

private theorem tangent_periodic (hc : NormalCurve L γ ν) (t s : ℝ) :
    tangent γ ν (t, s + L) = tangent γ ν (t, s) := by
  simp only [tangent, deriv_periodic hc.periodic s, deriv_periodic hc.normal_periodic s]

private theorem weight_periodic (hc : NormalCurve L γ ν) (t s : ℝ) :
    weight γ ν (t, s + L) = weight γ ν (t, s) := by
  simp only [weight, hc.tangent_periodic]

private theorem fderiv_weight_periodic (hc : NormalCurve L γ ν) (t s : ℝ) :
    fderiv ℝ (weight γ ν) (t, s + L) = fderiv ℝ (weight γ ν) (t, s) := by
  have e : (fun x : ℝ × ℝ => weight γ ν (x + (0, L))) = weight γ ν := funext fun x => by
    obtain ⟨a, b⟩ := x
    simp only [Prod.mk_add_mk, add_zero]
    exact hc.weight_periodic a b
  have : ((t, s + L) : ℝ × ℝ) = (t, s) + (0, L) := by simp
  rw [this, ← fderiv_comp_add_right, e]

private theorem fderiv_tube (hc : NormalCurve L γ ν) (q v : ℝ × ℝ) :
    fderiv ℝ (tube γ ν) q v = v.1 • ν q.2 + v.2 • tangent γ ν q := by
  have hd := (hc.analyticAt_tube q).differentiableAt
  rw [Tube.vec_expand (fderiv ℝ (tube γ ν) q) v, Tube.fderiv_apply_e₁ hd (tube_t q.1 q.2),
    Tube.fderiv_apply_e₂ hd (hc.tube_s q.1 q.2)]

private theorem exists_equiv (hc : NormalCurve L γ ν) (q : ℝ × ℝ) (hq : 0 < weight γ ν q) :
    ∃ i : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), (i : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ (tube γ ν) q := by
  have hU : (ν q.2).1 ^ 2 + (ν q.2).2 ^ 2 = 1 := hc.unit q.2
  have hO := hc.tangent_normal q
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
    rw [hc.fderiv_tube, hinvapp]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ext
    · linear_combination v.1 * hU + v.2 * hO
    · linear_combination (v.1 * W) * hO + v.2 * hinv
  · intro y
    rw [hc.fderiv_tube, hinvapp]
    obtain ⟨e1, e2⟩ := Tube.frame_decomp hU hO y.1 y.2
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination (-W) * e1 + (y.1 - (y.1 * (ν q.2).1 + y.2 * (ν q.2).2) * (ν q.2).1) *
        hinv
    · linear_combination (-W) * e2 + (y.2 - (y.1 * (ν q.2).1 + y.2 * (ν q.2).2) * (ν q.2).2) *
        hinv

private theorem hasStrict (hc : NormalCurve L γ ν) (q : ℝ × ℝ) (hq : 0 < weight γ ν q) :
    ∃ i : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasStrictFDerivAt (tube γ ν) (i : ℝ × ℝ →L[ℝ] ℝ × ℝ) q := by
  obtain ⟨i, hi⟩ := hc.exists_equiv q hq
  exact ⟨i, hi ▸ (hc.analyticAt_tube q).hasStrictFDerivAt⟩

/-- The first and second derivatives of `φ ∘ X` in normal coordinates. -/
private theorem normal_jet (hc : NormalCurve L γ ν) {φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hφ : AnalyticAt ℝ φ (tube γ ν q)) :
    d₁ (φ ∘ tube γ ν) q = fderiv ℝ φ (tube γ ν q) (ν q.2) ∧
    d₂ (φ ∘ tube γ ν) q = fderiv ℝ φ (tube γ ν q) (tangent γ ν q) ∧
    d₁ (d₁ (φ ∘ tube γ ν)) q = fderiv ℝ (fderiv ℝ φ) (tube γ ν q) (ν q.2) (ν q.2) ∧
    d₂ (d₂ (φ ∘ tube γ ν)) q =
      fderiv ℝ (fderiv ℝ φ) (tube γ ν q) (tangent γ ν q) (tangent γ ν q) +
        fderiv ℝ φ (tube γ ν q) (curvature γ ν q) := by
  obtain ⟨t, s⟩ := q
  have hX := hc.analyticAt_tube
  have D1 : ∀ t' s', AnalyticAt ℝ φ (tube γ ν (t', s')) →
      d₁ (φ ∘ tube γ ν) (t', s') = fderiv ℝ φ (tube γ ν (t', s')) (ν s') := fun t' s' h => by
    rw [Tube.d₁_eq_deriv (h.comp (hX _)).differentiableAt]
    exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt t' (tube_t t' s')).deriv
  have D2 : ∀ t' s', AnalyticAt ℝ φ (tube γ ν (t', s')) →
      d₂ (φ ∘ tube γ ν) (t', s') = fderiv ℝ φ (tube γ ν (t', s')) (tangent γ ν (t', s')) :=
    fun t' s' h => by
    rw [Tube.d₂_eq_deriv (h.comp (hX _)).differentiableAt]
    exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt s' (hc.tube_s t' s')).deriv
  have hev : ∀ᶠ q' in 𝓝 ((t, s) : ℝ × ℝ), AnalyticAt ℝ φ (tube γ ν q') :=
    (hX _).continuousAt.eventually hφ.eventually_analyticAt
  have hv : AnalyticAt ℝ (φ ∘ tube γ ν) (t, s) := hφ.comp (hX _)
  have hlt : Tendsto (fun t' => ((t', s) : ℝ × ℝ)) (𝓝 t) (𝓝 (t, s)) :=
    (continuous_id.prodMk continuous_const).tendsto t
  have hls : Tendsto (fun s' => ((t, s') : ℝ × ℝ)) (𝓝 s) (𝓝 (t, s)) :=
    (continuous_const.prodMk continuous_id).tendsto s
  refine ⟨D1 t s hφ, D2 t s hφ, ?_, ?_⟩
  · rw [Tube.d₁_eq_deriv (Tube.analyticAt_d₁ hv).differentiableAt]
    show deriv (fun t' => d₁ (φ ∘ tube γ ν) (t', s)) t = _
    have heq : (fun t' => d₁ (φ ∘ tube γ ν) (t', s)) =ᶠ[𝓝 t]
        fun t' => deriv (fun t'' => φ (tube γ ν (t'', s))) t' := by
      filter_upwards [hlt.eventually hev] with t' ht'
      rw [D1 t' s ht']
      exact ((ht'.differentiableAt.hasFDerivAt.comp_hasDerivAt t' (tube_t t' s)).deriv).symm
    rw [heq.deriv_eq]
    have := Tube.hasDerivAt_deriv_comp (c := fun t' => tube γ ν (t', s)) (c' := fun _ => ν s)
      (c'' := 0) hφ (Eventually.of_forall fun t' => tube_t t' s) (hasDerivAt_const _ _)
    refine this.deriv.trans ?_
    simp
  · rw [Tube.d₂_eq_deriv (Tube.analyticAt_d₂ hv).differentiableAt]
    show deriv (fun s' => d₂ (φ ∘ tube γ ν) (t, s')) s = _
    have heq : (fun s' => d₂ (φ ∘ tube γ ν) (t, s')) =ᶠ[𝓝 s]
        fun s' => deriv (fun s'' => φ (tube γ ν (t, s''))) s' := by
      filter_upwards [hls.eventually hev] with s' hs'
      rw [D2 t s' hs']
      exact ((hs'.differentiableAt.hasFDerivAt.comp_hasDerivAt s' (hc.tube_s t s')).deriv).symm
    rw [heq.deriv_eq]
    have := Tube.hasDerivAt_deriv_comp (c := fun s' => tube γ ν (t, s'))
      (c' := fun s' => tangent γ ν (t, s')) (c'' := curvature γ ν (t, s)) hφ
      (Eventually.of_forall fun s' => hc.tube_s t s') (hc.tangent_s t s)
    exact this.deriv

/-- **The equation in normal coordinates** is the Cartesian equation, pointwise. -/
private theorem normal_equation (hc : NormalCurve L γ ν) {H : PlaneArgs → ℝ} {φ : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ} (hφ : AnalyticAt ℝ φ (tube γ ν q)) (hw : 0 < weight γ ν q) :
    d₁ (d₁ (φ ∘ tube γ ν)) q = normalRHS γ ν H (jet (φ ∘ tube γ ν) q) ↔
      d₁ (d₁ φ) (tube γ ν q) + d₂ (d₂ φ) (tube γ ν q) =
        H (tube γ ν q, φ (tube γ ν q), (d₁ φ (tube γ ν q), d₂ φ (tube γ ν q))) := by
  obtain ⟨J1, J2, J11, J22⟩ := hc.normal_jet hφ
  have hsym : fderiv ℝ (fderiv ℝ φ) (tube γ ν q) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ φ) (tube γ ν q) (1, 0) (0, 1) :=
    (hφ.contDiffAt (n := ⊤).isSymmSndFDerivAt le_top) _ _
  have h11 : d₁ (d₁ φ) (tube γ ν q) = fderiv ℝ (fderiv ℝ φ) (tube γ ν q) (1, 0) (1, 0) :=
    Tube.fderiv_fderiv_apply hφ _ _
  have h22 : d₂ (d₂ φ) (tube γ ν q) = fderiv ℝ (fderiv ℝ φ) (tube γ ν q) (0, 1) (0, 1) :=
    Tube.fderiv_fderiv_apply hφ _ _
  have hd1 : d₁ φ (tube γ ν q) = fderiv ℝ φ (tube γ ν q) (1, 0) := rfl
  have hd2 : d₂ φ (tube γ ν q) = fderiv ℝ φ (tube γ ν q) (0, 1) := rfl
  have hU : (ν q.2).1 ^ 2 + (ν q.2).2 ^ 2 = 1 := hc.unit q.2
  have hO := hc.tangent_normal q
  have hR := hc.curvature_normal q
  have hwT : weight γ ν q = (tangent γ ν q).1 ^ 2 + (tangent γ ν q).2 ^ 2 := rfl
  have hw0 : (tangent γ ν q).1 ^ 2 + (tangent γ ν q).2 ^ 2 ≠ 0 := hwT ▸ hw.ne'
  have hinv : ((tangent γ ν q).1 ^ 2 + (tangent γ ν q).2 ^ 2) *
      ((tangent γ ν q).1 ^ 2 + (tangent γ ν q).2 ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hw0
  have hgrad : d₁ (φ ∘ tube γ ν) q • ν q.2 +
      (d₂ (φ ∘ tube γ ν) q / weight γ ν q) • tangent γ ν q =
      (d₁ φ (tube γ ν q), d₂ φ (tube γ ν q)) := by
    rw [J1, J2, hwT, Tube.lin_expand (fderiv ℝ φ (tube γ ν q)) (ν q.2),
      Tube.lin_expand (fderiv ℝ φ (tube γ ν q)) (tangent γ ν q), hd1, hd2]
    obtain ⟨e1, e2⟩ := Tube.frame_decomp hU hO (fderiv ℝ φ (tube γ ν q) (1, 0))
      (fderiv ℝ φ (tube γ ν q) (0, 1))
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      div_eq_mul_inv]
    · linear_combination (-((tangent γ ν q).1 ^ 2 + (tangent γ ν q).2 ^ 2)⁻¹) * e1 +
        (fderiv ℝ φ (tube γ ν q) (1, 0) - (fderiv ℝ φ (tube γ ν q) (1, 0) * (ν q.2).1 +
          fderiv ℝ φ (tube γ ν q) (0, 1) * (ν q.2).2) * (ν q.2).1) * hinv
    · linear_combination (-((tangent γ ν q).1 ^ 2 + (tangent γ ν q).2 ^ 2)⁻¹) * e2 +
        (fderiv ℝ φ (tube γ ν q) (0, 1) - (fderiv ℝ φ (tube γ ν q) (1, 0) * (ν q.2).1 +
          fderiv ℝ φ (tube γ ν q) (0, 1) * (ν q.2).2) * (ν q.2).2) * hinv
  have hlap : d₁ (d₁ φ) (tube γ ν q) + d₂ (d₂ φ) (tube γ ν q) =
      d₁ (d₁ (φ ∘ tube γ ν)) q +
        d₁ (weight γ ν) q * d₁ (φ ∘ tube γ ν) q / (2 * weight γ ν q) +
        d₂ (d₂ (φ ∘ tube γ ν)) q / weight γ ν q -
        d₂ (weight γ ν) q * d₂ (φ ∘ tube γ ν) q / (2 * weight γ ν q ^ 2) := by
    rw [h11, h22, J11, J22, J1, J2, hc.weight_d₁, hc.weight_d₂, hwT,
      Tube.bilin_expand (fderiv ℝ (fderiv ℝ φ) (tube γ ν q)) (ν q.2) (ν q.2),
      Tube.bilin_expand (fderiv ℝ (fderiv ℝ φ) (tube γ ν q)) (tangent γ ν q) (tangent γ ν q),
      Tube.lin_expand (fderiv ℝ φ (tube γ ν q)) (ν q.2),
      Tube.lin_expand (fderiv ℝ φ (tube γ ν q)) (tangent γ ν q),
      Tube.lin_expand (fderiv ℝ φ (tube γ ν q)) (curvature γ ν q), hsym]
    have := Tube.laplacian_alg (B11 := fderiv ℝ (fderiv ℝ φ) (tube γ ν q) (1, 0) (1, 0))
      (B12 := fderiv ℝ (fderiv ℝ φ) (tube γ ν q) (1, 0) (0, 1))
      (B22 := fderiv ℝ (fderiv ℝ φ) (tube γ ν q) (0, 1) (0, 1))
      (p1 := fderiv ℝ φ (tube γ ν q) (1, 0)) (p2 := fderiv ℝ φ (tube γ ν q) (0, 1)) hU hO hR hw0
    linear_combination this
  have hrhs : normalRHS γ ν H (jet (φ ∘ tube γ ν) q) =
      H (tube γ ν q, φ (tube γ ν q), (d₁ φ (tube γ ν q), d₂ φ (tube γ ν q))) -
        d₁ (weight γ ν) q * d₁ (φ ∘ tube γ ν) q / (2 * weight γ ν q) -
        d₂ (d₂ (φ ∘ tube γ ν)) q / weight γ ν q +
        d₂ (weight γ ν) q * d₂ (φ ∘ tube γ ν) q / (2 * weight γ ν q ^ 2) := by
    rw [← hgrad]
    rfl
  rw [hrhs]
  constructor <;> intro h <;> linarith

private theorem rhs_periodic (hc : NormalCurve L γ ν) (H : PlaneArgs → ℝ) (t s z : ℝ) (p r : ℝ × ℝ) :
    normalRHS γ ν H ((t, s + L), z, p, r) = normalRHS γ ν H ((t, s), z, p, r) := by
  have e1 : d₁ (weight γ ν) (t, s + L) = d₁ (weight γ ν) (t, s) := by
    simp only [d₁, hc.fderiv_weight_periodic]
  have e2 : d₂ (weight γ ν) (t, s + L) = d₂ (weight γ ν) (t, s) := by
    simp only [d₂, hc.fderiv_weight_periodic]
  simp only [normalRHS, hc.tube_periodic, hc.normal_periodic s, hc.weight_periodic,
    hc.tangent_periodic, e1, e2]

private theorem map_nhds (hc : NormalCurve L γ ν) (s : ℝ) :
    Filter.map (tube γ ν) (𝓝 (0, s)) = 𝓝 (γ s) := by
  obtain ⟨i, hi⟩ := hc.hasStrict (0, s) (hc.weight_pos0 s)
  rw [hi.map_nhds_eq_of_equiv]
  simp [tube]

end NormalCurve

private theorem d₁_congr {u v : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : u =ᶠ[𝓝 q] v) : d₁ u q = d₁ v q := by
  unfold d₁; rw [h.fderiv_eq]

private theorem d₂_congr {u v : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : u =ᶠ[𝓝 q] v) : d₂ u q = d₂ v q := by
  unfold d₂; rw [h.fderiv_eq]

private theorem jet_congr {u v : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : u =ᶠ[𝓝 q] v) :
    jet u q = jet v q ∧ d₁ (d₁ u) q = d₁ (d₁ v) q := by
  have h1 : d₁ u =ᶠ[𝓝 q] d₁ v := (h.fderiv (𝕜 := ℝ)).mono fun x hx => by simp only [d₁, hx]
  have h2 : d₂ u =ᶠ[𝓝 q] d₂ v := (h.fderiv (𝕜 := ℝ)).mono fun x hx => by simp only [d₂, hx]
  refine ⟨?_, d₁_congr h1⟩
  show (q, u q, (d₁ u q, d₂ u q), (d₂ (d₁ u) q, d₂ (d₂ u) q)) =
    (q, v q, (d₁ v q, d₂ v q), (d₂ (d₁ v) q, d₂ (d₂ v) q))
  rw [h.eq_of_nhds, h1.eq_of_nhds, h2.eq_of_nhds, d₂_congr h1, d₂_congr h2]

namespace CurveData

variable {L : ℝ} {γ ν : ℝ → ℝ × ℝ} {H : PlaneArgs → ℝ} {g h : ℝ → ℝ}

private theorem rhs_analytic (data : CurveData L γ ν H g h) (s : ℝ) :
    AnalyticAt ℝ (normalRHS γ ν H) (initialJet g h s) := by
  have hc := data.curve
  set x := initialJet g h s with hx
  have hq : AnalyticAt ℝ (fun a : Args => a.1) x := analyticAt_fst
  have h2 : AnalyticAt ℝ (fun a : Args => a.2) x := analyticAt_snd
  have hz : AnalyticAt ℝ (fun a : Args => a.2.1) x :=
    AnalyticAt.comp (g := fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => p.1) analyticAt_fst h2
  have h22 : AnalyticAt ℝ (fun a : Args => a.2.2) x :=
    AnalyticAt.comp (g := fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => p.2) analyticAt_snd h2
  have hP : AnalyticAt ℝ (fun a : Args => a.2.2.1) x :=
    AnalyticAt.comp (g := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1) analyticAt_fst h22
  have hR : AnalyticAt ℝ (fun a : Args => a.2.2.2) x :=
    AnalyticAt.comp (g := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2) analyticAt_snd h22
  have hp1 : AnalyticAt ℝ (fun a : Args => a.2.2.1.1) x :=
    AnalyticAt.comp (g := fun p : ℝ × ℝ => p.1) analyticAt_fst hP
  have hp2 : AnalyticAt ℝ (fun a : Args => a.2.2.1.2) x :=
    AnalyticAt.comp (g := fun p : ℝ × ℝ => p.2) analyticAt_snd hP
  have hr2 : AnalyticAt ℝ (fun a : Args => a.2.2.2.2) x :=
    AnalyticAt.comp (g := fun p : ℝ × ℝ => p.2) analyticAt_snd hR
  have hs2 : AnalyticAt ℝ (fun a : Args => a.1.2) x :=
    AnalyticAt.comp (g := fun p : ℝ × ℝ => p.2) analyticAt_snd hq
  have hX : AnalyticAt ℝ (fun a : Args => tube γ ν a.1) x := (hc.analyticAt_tube x.1).comp hq
  have hν : AnalyticAt ℝ (fun a : Args => ν a.1.2) x :=
    AnalyticAt.comp (g := ν) (f := fun a : Args => a.1.2) (hc.normal_analytic x.1.2) hs2
  have hT : AnalyticAt ℝ (fun a : Args => tangent γ ν a.1) x :=
    (hc.analyticAt_tangent x.1).comp hq
  have hW : AnalyticAt ℝ (fun a : Args => weight γ ν a.1) x := (hc.analyticAt_weight x.1).comp hq
  have hW1 : AnalyticAt ℝ (fun a : Args => d₁ (weight γ ν) a.1) x :=
    (Tube.analyticAt_d₁ (hc.analyticAt_weight x.1)).comp hq
  have hW2 : AnalyticAt ℝ (fun a : Args => d₂ (weight γ ν) a.1) x :=
    (Tube.analyticAt_d₂ (hc.analyticAt_weight x.1)).comp hq
  have hw0 : weight γ ν x.1 ≠ 0 := (hc.weight_pos0 s).ne'
  have hgrad : AnalyticAt ℝ (fun a : Args =>
      a.2.2.1.1 • ν a.1.2 + (a.2.2.1.2 / weight γ ν a.1) • tangent γ ν a.1) x :=
    (hp1.smul hν).add ((hp2.div hW hw0).smul hT)
  have hpt : (tube γ ν x.1, x.2.1,
      x.2.2.1.1 • ν x.1.2 + (x.2.2.1.2 / weight γ ν x.1) • tangent γ ν x.1) =
      (γ s, g s, h s • ν s + (deriv g s / lengthSq (deriv γ s)) • deriv γ s) := by
    simp [hx, initialJet, tube, tangent, weight]
  have hH : AnalyticAt ℝ H (tube γ ν x.1, x.2.1,
      x.2.2.1.1 • ν x.1.2 + (x.2.2.1.2 / weight γ ν x.1) • tangent γ ν x.1) := by
    rw [hpt]; exact data.H_analytic s
  have hHc : AnalyticAt ℝ (fun a : Args => H (tube γ ν a.1, a.2.1,
      a.2.2.1.1 • ν a.1.2 + (a.2.2.1.2 / weight γ ν a.1) • tangent γ ν a.1)) x :=
    AnalyticAt.comp (g := H) (f := fun a : Args => (tube γ ν a.1, a.2.1,
      a.2.2.1.1 • ν a.1.2 + (a.2.2.1.2 / weight γ ν a.1) • tangent γ ν a.1)) hH
      (hX.prod (hz.prod hgrad))
  have h2w : (2 : ℝ) * weight γ ν x.1 ≠ 0 := mul_ne_zero two_ne_zero hw0
  have h2w2 : (2 : ℝ) * weight γ ν x.1 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hw0)
  have hc2 : AnalyticAt ℝ (fun _ : Args => (2 : ℝ)) x := analyticAt_const
  exact ((hHc.sub ((hW1.mul hp1).div (hc2.mul hW) h2w)).sub (hr2.div hW hw0)).add
    ((hW2.mul hp2).div (hc2.mul (hW.pow 2)) h2w2)

private theorem descent (data : CurveData L γ ν H g h) {δ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : Solution (normalRHS γ ν H) g h δ u) (hper : PeriodicOnStrip L δ u) :
    ∃ ε ∈ Set.Ioc 0 δ, (∀ q ∈ strip ε, 0 < weight γ ν q) ∧
      ∃ ψ, CurveSolution γ ν H g h (tube γ ν '' strip ε) ψ ∧
        Set.EqOn (ψ ∘ tube γ ν) u (strip ε) := by
  classical
  have hc := data.curve
  have hL := hc.period_pos
  have hwc : Continuous (weight γ ν) :=
    continuous_iff_continuousAt.2 fun q => (hc.analyticAt_weight q).continuousAt
  have hXc : Continuous (tube γ ν) :=
    continuous_iff_continuousAt.2 fun q => (hc.analyticAt_tube q).continuousAt
  obtain ⟨ε₁, hε₁, hpos⟩ := Tube.exists_strip_pos hL hwc hc.weight_periodic hc.weight_pos0
  have h0 : ∀ s, tube γ ν (0, s) = γ s := fun s => by simp [tube]
  have hloc : ∀ s, ∃ N ∈ 𝓝 ((0 : ℝ), s), Set.InjOn (tube γ ν) N := fun s => by
    obtain ⟨i, hi⟩ := hc.hasStrict (0, s) (hc.weight_pos0 s)
    refine ⟨(hi.toOpenPartialHomeomorph _).source,
      (hi.toOpenPartialHomeomorph _).open_source.mem_nhds hi.mem_toOpenPartialHomeomorph_source, ?_⟩
    have := (hi.toOpenPartialHomeomorph _).injOn
    rwa [hi.toOpenPartialHomeomorph_coe] at this
  obtain ⟨ε₂, hε₂, hinj⟩ := Tube.exists_strip_injective hL hXc hc.tube_periodic
    (fun s r e => hc.embedded s r (by rwa [h0, h0] at e)) hloc
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min (min ε₁ ε₂) δ := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ lt_min (lt_min hε₁ hε₂) hu.width
  have hmono : ∀ {a b : ℝ}, a ≤ b → strip a ⊆ strip b := fun hab q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩
  have hS1 : strip ε ⊆ strip ε₁ := hmono (hεdef ▸ (min_le_left _ _).trans (min_le_left _ _))
  have hS2 : strip ε ⊆ strip ε₂ := hmono (hεdef ▸ (min_le_left _ _).trans (min_le_right _ _))
  have hSδ : strip ε ⊆ strip δ := hmono (hεdef ▸ min_le_right _ _)
  have hSo : IsOpen (strip ε) := isOpen_Ioo.prod isOpen_univ
  have h0S : ∀ s, ((0 : ℝ), s) ∈ strip ε := fun s => ⟨⟨by linarith, hε⟩, trivial⟩
  let ψ : ℝ × ℝ → ℝ := fun y =>
    if hy : ∃ q ∈ strip ε, tube γ ν q = y then u hy.choose else 0
  have hψ : ∀ q ∈ strip ε, ψ (tube γ ν q) = u q := by
    intro q hq
    have hy : ∃ q' ∈ strip ε, tube γ ν q' = tube γ ν q := ⟨q, hq, rfl⟩
    have hspec := hy.choose_spec
    show (if hy' : ∃ q' ∈ strip ε, tube γ ν q' = tube γ ν q then u hy'.choose else 0) = u q
    rw [dite_eq_left hy]
    obtain ⟨h1, k, hk⟩ := hinj _ (hS2 hspec.1) q (hS2 hq) hspec.2
    have e : hy.choose = (q.1, q.2 + k * L) := Prod.ext h1 (by simp only; linarith)
    rw [e]
    exact (hper q.1 (hSδ hq).1).int_mul k q.2
  have hmap : ∀ q ∈ strip ε, Filter.map (tube γ ν) (𝓝 q) = 𝓝 (tube γ ν q) := fun q hq => by
    obtain ⟨i, hi⟩ := hc.hasStrict q (hpos q (hS1 hq))
    exact hi.map_nhds_eq_of_equiv
  have hopen : IsOpen (tube γ ν '' strip ε) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨q, hq, rfl⟩
    rw [← hmap q hq]
    exact image_mem_map (hSo.mem_nhds hq)
  have hana : ∀ q ∈ strip ε, AnalyticAt ℝ ψ (tube γ ν q) := by
    intro q hq
    obtain ⟨i, hi⟩ := hc.hasStrict q (hpos q (hS1 hq))
    have hA := Tube.analyticAt_localInverse (hc.analyticAt_tube q) hi
    have hφq : hi.localInverse (tube γ ν) i q (tube γ ν q) = q := hi.localInverse_apply_image
    have huA : AnalyticAt ℝ u (hi.localInverse (tube γ ν) i q (tube γ ν q)) := by
      rw [hφq]; exact hu.analytic q (hSδ hq)
    refine (huA.comp hA).congr ?_
    have hS : ∀ᶠ y in 𝓝 (tube γ ν q), hi.localInverse (tube γ ν) i q y ∈ strip ε :=
      hi.localInverse_continuousAt.preimage_mem_nhds (by rw [hφq]; exact hSo.mem_nhds hq)
    filter_upwards [hS, hi.eventually_right_inverse] with y hyS hyr
    simp only [Function.comp_apply]
    rw [← hψ _ hyS, hyr]
  have hev : ∀ q ∈ strip ε, u =ᶠ[𝓝 q] ψ ∘ tube γ ν := fun q hq => by
    filter_upwards [hSo.mem_nhds hq] with q' hq'
    exact (hψ q' hq').symm
  refine ⟨ε, ⟨hε, hεdef ▸ min_le_right _ _⟩, fun q hq => hpos q (hS1 hq), ψ, ?_,
    fun q hq => hψ q hq⟩
  refine ⟨hopen, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨s, rfl⟩
    exact ⟨(0, s), h0S s, h0 s⟩
  · rintro y ⟨q, hq, rfl⟩
    exact hana q hq
  · rintro y ⟨q, hq, rfl⟩
    have hj := jet_congr (hev q hq)
    have heq := hu.equation q (hSδ hq)
    rw [hj.1, hj.2] at heq
    exact (hc.normal_equation (hana q hq) (hpos q (hS1 hq))).1 heq
  · intro s
    rw [← h0 s, hψ _ (h0S s)]
    exact hu.value s
  · intro s
    have hj : d₁ (ψ ∘ tube γ ν) (0, s) = fderiv ℝ ψ (tube γ ν (0, s)) (ν s) :=
      (hc.normal_jet (hana (0, s) (h0S s))).1
    rw [← h0 s, ← hj, ← d₁_congr (hev _ (h0S s))]
    exact hu.velocity s

private theorem arc (data : CurveData L γ ν H g h) (s : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : CurveSolutionAt γ ν H g h s φ) : SolutionAt (normalRHS γ ν H) g h s (φ ∘ tube γ ν) := by
  have hc := data.curve
  obtain ⟨hA, hEq, hData⟩ := hφ
  have h0 : ∀ r, tube γ ν (0, r) = γ r := fun r => by simp [tube]
  have hT : Tendsto (tube γ ν) (𝓝 ((0 : ℝ), s)) (𝓝 (γ s)) := by
    have := (hc.analyticAt_tube ((0 : ℝ), s)).continuousAt
    rwa [ContinuousAt, h0] at this
  have hAn : ∀ᶠ q in 𝓝 ((0 : ℝ), s), AnalyticAt ℝ φ (tube γ ν q) :=
    hT.eventually hA.eventually_analyticAt
  have hw : ∀ᶠ q in 𝓝 ((0 : ℝ), s), 0 < weight γ ν q :=
    (hc.analyticAt_weight _).continuousAt.eventually (lt_mem_nhds (hc.weight_pos0 s))
  have hl : Tendsto (fun r : ℝ => ((0 : ℝ), r)) (𝓝 s) (𝓝 ((0 : ℝ), s)) :=
    (continuous_const.prodMk continuous_id).tendsto s
  refine ⟨?_, ?_, ?_⟩
  · have hA' : AnalyticAt ℝ φ (tube γ ν (0, s)) := by rw [h0]; exact hA
    exact hA'.comp (hc.analyticAt_tube _)
  · filter_upwards [hw, hAn, hT.eventually hEq] with q hwq hAq hEq'
    exact (hc.normal_equation hAq hwq).2 hEq'
  · filter_upwards [hData, hl.eventually hAn] with r hr hAr
    refine ⟨by simp only [Function.comp_apply, h0, hr.1], ?_⟩
    have hj : d₁ (φ ∘ tube γ ν) (0, r) = fderiv ℝ φ (tube γ ν (0, r)) (ν r) :=
      (hc.normal_jet hAr).1
    rw [hj, h0]
    exact hr.2

end CurveData

/-- Normal coordinates for the second-order Cauchy problem. The normal coefficient is one.
The transformed data satisfy CK. A periodic solution descends on a thinner tube.
The last two clauses transfer germ uniqueness to Cartesian coordinates on an arc. -/
theorem normalCoordinates {L : ℝ} {γ ν : ℝ → ℝ × ℝ} {H : PlaneArgs → ℝ} {g h : ℝ → ℝ}
    (data : CurveData L γ ν H g h) :
    Data L (normalRHS γ ν H) g h ∧
    (∀ δ u, Solution (normalRHS γ ν H) g h δ u → PeriodicOnStrip L δ u →
      ∃ ε ∈ Set.Ioc 0 δ, (∀ q ∈ strip ε, 0 < weight γ ν q) ∧
        ∃ ψ, CurveSolution γ ν H g h (tube γ ν '' strip ε) ψ ∧
          Set.EqOn (ψ ∘ tube γ ν) u (strip ε)) ∧
    (∀ s φ, CurveSolutionAt γ ν H g h s φ →
      SolutionAt (normalRHS γ ν H) g h s (φ ∘ tube γ ν)) ∧
    ∀ s, Filter.map (tube γ ν) (𝓝 (0, s)) = 𝓝 (γ s) := by
  have hc := data.curve
  exact ⟨⟨hc.period_pos, data.g_periodic, data.h_periodic, data.g_analytic, data.h_analytic,
      fun t s z p r => hc.rhs_periodic H t s z p r, data.rhs_analytic⟩,
    fun δ u hu hper => data.descent hu hper, fun s φ hφ => data.arc s φ hφ,
    fun s => hc.map_nhds s⟩

end QS.CK
