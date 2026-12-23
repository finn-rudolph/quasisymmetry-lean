module

public import QS.Defs.FamilyTranslation
public import QS.Proofs.IsodynamicJoinGeometryLocal
import QS.Proofs.IsodynamicJoinGeometryLeaf
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Flux jets in the label `s`.

With `φⱼ = ∂ₜʲ F(X_t 0)` at `t₀` (`j ≤ 2`, independent of the angles by
`HasFluxStrengthJet B X t₀ 2`), the remainder `r = F - (φ₀ + φ₁ (s - t₀) + φ₂ (s - t₀)² / 2)`
has `Dr = 0` and `D²r = 0` on the join. Using the label `s` avoids a `τ''` term from the
primitive `Ψ = τ ∘ s`. Along each family curve `γ(t) = X_t u`, `r ∘ γ` has zero 2-jet at `t₀`;
`r = 0` on the join kills `Dr` on the tangent plane, and `Dr = 0` on the join kills `D²r(ξ, ·)`
for tangent `ξ`; `D²r(γ', γ') = (r ∘ γ)''(t₀)`; symmetry and `E3 = T S₀ ⊕ ℝ γ'` finish. -/

public section

namespace QS.JoinShear

open Set Filter Topology QS.IsodynamicJoin
open scoped ContDiff

/-- The flux remainder `r = F - (φ₀ + φ₁ (s - t₀) + φ₂ (s - t₀)² / 2)`. -/
@[expose] noncomputable def fluxRemainder (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (t₀ : ℝ)
    (y : E3) : ℝ :=
  strengthSq B y - (strengthSq B (X t₀ 0) + deriv (fun t => strengthSq B (X t 0)) t₀ * (s y - t₀) +
    iteratedDeriv 2 (fun t => strengthSq B (X t 0)) t₀ / 2 * (s y - t₀) ^ 2)

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3} {M N : ℤ}
  {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}

theorem contDiffOn_fluxRemainder (hset : FrontierSetting V B p s I X M N Φ Z o e t₀) :
    ContDiffOn ℝ ∞ (fluxRemainder B s X t₀) V := by
  have hB := hset.band.equilibrium.field_smooth
  have hs := hset.band.label.smooth
  have hF : ContDiffOn ℝ ∞ (fun y => ‖B y‖ ^ 2) V := hB.norm_sq ℝ
  have h1 : ContDiffOn ℝ ∞ (fun y => s y - t₀) V := hs.sub contDiffOn_const
  exact hF.sub ((contDiffOn_const.add (contDiffOn_const.mul h1)).add
    (contDiffOn_const.mul (h1.pow 2)))

/-- Along a family curve `t ↦ X_t u`, the remainder has zero first and second derivatives at
`t₀` (the flux jet through order two). -/
theorem fluxRemainder_curve (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hjet : HasFluxStrengthJet B X t₀ 2) (u : ℝ × ℝ) :
    deriv (fun t => fluxRemainder B s X t₀ (X t u)) t₀ = 0 ∧
      deriv (deriv (fun t => fluxRemainder B s X t₀ (X t u))) t₀ = 0 := by
  have hI := hset.band.label.interval_open
  have ht₀ := hset.mem
  have hfam := hset.translation.family
  have hB := hset.band.equilibrium.field_smooth
  set φ₁ := deriv (fun t => strengthSq B (X t 0)) t₀ with hφ₁
  set φ₂ := iteratedDeriv 2 (fun t => strengthSq B (X t 0)) t₀ with hφ₂
  set c := strengthSq B (X t₀ 0) with hc
  set g : ℝ → ℝ := fun t => strengthSq B (X t u) with hgdef
  have hγ : ContDiffOn ℝ ∞ (fun t => X t u) I :=
    hfam.smooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht => ⟨ht, mem_univ _⟩)
  have hFsm : ContDiffOn ℝ ∞ (strengthSq B) V := by
    have : strengthSq B = fun y => ‖B y‖ ^ 2 := rfl
    rw [this]; exact hB.norm_sq ℝ
  have hg : ContDiffOn ℝ ∞ g I :=
    hFsm.comp hγ (fun t ht => (chart_mem (hfam.chart t ht) u).1)
  have heq : ∀ t ∈ I, fluxRemainder B s X t₀ (X t u) =
      g t - (c + φ₁ * (t - t₀) + φ₂ / 2 * (t - t₀) ^ 2) := by
    intro t ht
    have := (chart_mem (hfam.chart t ht) u).2
    simp only [fluxRemainder, this, hgdef, hc, hφ₁, hφ₂]
  have hg1 : deriv g t₀ = φ₁ := by
    have := hjet 1 (by norm_num) u 0
    simpa [iteratedDeriv_one] using this
  have hg2 : deriv (deriv g) t₀ = φ₂ := by
    have := hjet 2 le_rfl u 0
    rw [iteratedDeriv_succ, iteratedDeriv_one] at this
    rw [hφ₂, ← this]
  have hgd : ∀ t ∈ I, DifferentiableAt ℝ g t := fun t ht =>
    (hg.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)
  have hdg : ContDiffOn ℝ ∞ (deriv g) I := hg.deriv_of_isOpen hI (by simp)
  have hdgd : DifferentiableAt ℝ (deriv g) t₀ :=
    (hdg.contDiffAt (hI.mem_nhds ht₀)).differentiableAt (by simp)
  have hq1 : ∀ t, HasDerivAt (fun t => c + φ₁ * (t - t₀) + φ₂ / 2 * (t - t₀) ^ 2)
      (φ₁ + φ₂ * (t - t₀)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have h2 := ((h1.const_mul φ₁).const_add c).add ((h1.pow 2).const_mul (φ₂ / 2))
    convert h2 using 1
    push_cast
    ring
  have hq2 : HasDerivAt (fun t => φ₁ + φ₂ * (t - t₀)) φ₂ t₀ := by
    have h1 : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have h2 := (h1.const_mul φ₂).const_add φ₁
    convert h2 using 1
    ring
  have hd1 : ∀ t ∈ I, deriv (fun t => fluxRemainder B s X t₀ (X t u)) t =
      deriv g t - (φ₁ + φ₂ * (t - t₀)) := by
    intro t ht
    have hev : (fun t => fluxRemainder B s X t₀ (X t u)) =ᶠ[𝓝 t]
        fun t => g t - (c + φ₁ * (t - t₀) + φ₂ / 2 * (t - t₀) ^ 2) :=
      eventually_of_mem (hI.mem_nhds ht) heq
    rw [hev.deriv_eq]
    exact ((hgd t ht).hasDerivAt.sub (hq1 t)).deriv
  constructor
  · rw [hd1 t₀ ht₀, hg1]; ring
  · have hev2 : deriv (fun t => fluxRemainder B s X t₀ (X t u)) =ᶠ[𝓝 t₀]
        fun t => deriv g t - (φ₁ + φ₂ * (t - t₀)) := eventually_of_mem (hI.mem_nhds ht₀) hd1
    have hsub : HasDerivAt (fun t => deriv g t - (φ₁ + φ₂ * (t - t₀)))
        (deriv (deriv g) t₀ - φ₂) t₀ := hdgd.hasDerivAt.sub hq2
    rw [hev2.deriv_eq, hsub.deriv, hg2]
    ring

/-- At first order, `Dr = 0` on the join. -/
theorem fderiv_fluxRemainder (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hjet : HasFluxStrengthJet B X t₀ 2) {y : E3} (hy : y ∈ leaf V s t₀) :
    fderiv ℝ (fluxRemainder B s X t₀) y = 0 := by
  have hV := hset.band.label.isOpen
  have hs := hset.band.label.smooth
  have hreg := hset.band.label.regular
  have hI := hset.band.label.interval_open
  have ht₀ := hset.mem
  have hfam := hset.translation.family
  have hX := hfam.chart t₀ ht₀
  obtain ⟨u, rfl⟩ := chart_surj hX hy
  set r := fluxRemainder B s X t₀ with hr
  have hr0 : ∀ u', r (X t₀ u') = 0 := by
    intro u'
    have hm := (chart_mem hX u').2
    have h0 := hjet 0 (Nat.zero_le 2) u' 0
    simp only [iteratedDeriv_zero] at h0
    simp only [hr, fluxRemainder, hm, h0, sub_self]
    ring
  have hrd : DifferentiableAt ℝ r (X t₀ u) :=
    diffAt_of_smooth hV (contDiffOn_fluxRemainder hset) hy.1
  have hXd : DifferentiableAt ℝ (X t₀) u := hX.contDiff.differentiable (by simp) u
  have hsd : DifferentiableAt ℝ s (X t₀ u) := diffAt_of_smooth hV hs hy.1
  have htan : ∀ v, fderiv ℝ r (X t₀ u) (fderiv ℝ (X t₀) u v) = 0 := by
    intro v
    have h1 : fderiv ℝ (r ∘ X t₀) u = (fderiv ℝ r (X t₀ u)).comp (fderiv ℝ (X t₀) u) :=
      fderiv_comp u hrd hXd
    have h2 : r ∘ X t₀ = fun _ => 0 := funext hr0
    rw [h2, fderiv_const_apply] at h1
    exact (congrArg (fun L => L v) h1).symm
  -- the transversal direction `γ' = ∂ₜ X_t u`
  have hγ : ContDiffOn ℝ ∞ (fun t => X t u) I :=
    hfam.smooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht => ⟨ht, mem_univ _⟩)
  have hγd : HasDerivAt (fun t => X t u) (deriv (fun t => X t u) t₀) t₀ :=
    ((hγ.contDiffAt (hI.mem_nhds ht₀)).differentiableAt (by simp)).hasDerivAt
  set γ' := deriv (fun t => X t u) t₀ with hγ'
  have hs1 : inner ℝ (gradient s (X t₀ u)) γ' = 1 := by
    have h1 : HasDerivAt (fun t => s (X t u)) (fderiv ℝ s (X t₀ u) γ') t₀ :=
      hsd.hasFDerivAt.comp_hasDerivAt t₀ hγd
    have h2 : HasDerivAt (fun t => s (X t u)) 1 t₀ := by
      have hev : (fun t => s (X t u)) =ᶠ[𝓝 t₀] id := by
        filter_upwards [hI.mem_nhds ht₀] with t ht
        exact (chart_mem (hfam.chart t ht) u).2
      exact (hasDerivAt_id t₀).congr_of_eventuallyEq hev
    rw [← fderiv_eq_inner_gradient]; exact h1.unique h2
  have hrγ : fderiv ℝ r (X t₀ u) γ' = 0 := by
    have := (hrd.hasFDerivAt.comp_hasDerivAt t₀ hγd).deriv
    rw [← (fluxRemainder_curve hset hjet u).1]
    exact this.symm
  ext1 ξ
  obtain ⟨v, hv⟩ := exists_fderiv_eq hXd (hX.immersion u) hsd (fun u' => (chart_mem hX u').2)
    (hreg _ hy.1) (ξ := ξ - inner ℝ (gradient s (X t₀ u)) ξ • γ')
    (by rw [inner_sub_right, real_inner_smul_right, hs1]; ring)
  have hξ : ξ = fderiv ℝ (X t₀) u v + inner ℝ (gradient s (X t₀ u)) ξ • γ' := by
    rw [hv]; abel
  rw [hξ, map_add, map_smul, htan, hrγ]
  simp

/-- At second order, `D²r = 0` on the join. -/
theorem fderiv_fderiv_fluxRemainder (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hjet : HasFluxStrengthJet B X t₀ 2) {y : E3} (hy : y ∈ leaf V s t₀) :
    fderiv ℝ (fderiv ℝ (fluxRemainder B s X t₀)) y = 0 := by
  have hV := hset.band.label.isOpen
  have hs := hset.band.label.smooth
  have hreg := hset.band.label.regular
  have hI := hset.band.label.interval_open
  have ht₀ := hset.mem
  have hfam := hset.translation.family
  have hX := hfam.chart t₀ ht₀
  obtain ⟨u, rfl⟩ := chart_surj hX hy
  set r := fluxRemainder B s X t₀ with hr
  have hrsm := contDiffOn_fluxRemainder hset
  have hr2 : ContDiffAt ℝ 2 r (X t₀ u) := (hrsm.contDiffAt (hV.mem_nhds hy.1)).of_le (by simp)
  have hDd : DifferentiableAt ℝ (fderiv ℝ r) (X t₀ u) :=
    (hr2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hr2.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hXd : DifferentiableAt ℝ (X t₀) u := hX.contDiff.differentiable (by simp) u
  have hsd : DifferentiableAt ℝ s (X t₀ u) := diffAt_of_smooth hV hs hy.1
  have htan : ∀ v, fderiv ℝ (fderiv ℝ r) (X t₀ u) (fderiv ℝ (X t₀) u v) = 0 := by
    intro v
    have h1 : fderiv ℝ ((fderiv ℝ r) ∘ X t₀) u =
        (fderiv ℝ (fderiv ℝ r) (X t₀ u)).comp (fderiv ℝ (X t₀) u) := fderiv_comp u hDd hXd
    have h2 : (fderiv ℝ r) ∘ X t₀ = fun _ => 0 :=
      funext fun u' => fderiv_fluxRemainder hset hjet (chart_mem hX u')
    rw [h2, fderiv_const_apply] at h1
    exact (congrArg (fun L => L v) h1).symm
  -- the curve `γ(t) = X_t u` and its first two derivatives
  have hγ : ContDiffOn ℝ ∞ (fun t => X t u) I :=
    hfam.smooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht => ⟨ht, mem_univ _⟩)
  have hγd : ∀ t ∈ I, HasDerivAt (fun t => X t u) (deriv (fun t => X t u) t) t := fun t ht =>
    ((hγ.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hdγ : ContDiffOn ℝ ∞ (deriv (fun t => X t u)) I := hγ.deriv_of_isOpen hI (by simp)
  have hdγd : HasDerivAt (deriv (fun t => X t u)) (deriv (deriv (fun t => X t u)) t₀) t₀ :=
    ((hdγ.contDiffAt (hI.mem_nhds ht₀)).differentiableAt (by simp)).hasDerivAt
  set γ' := deriv (fun t => X t u) t₀ with hγ'
  have hs1 : inner ℝ (gradient s (X t₀ u)) γ' = 1 := by
    have h1 : HasDerivAt (fun t => s (X t u)) (fderiv ℝ s (X t₀ u) γ') t₀ :=
      hsd.hasFDerivAt.comp_hasDerivAt t₀ (hγd t₀ ht₀)
    have h2 : HasDerivAt (fun t => s (X t u)) 1 t₀ := by
      have hev : (fun t => s (X t u)) =ᶠ[𝓝 t₀] id := by
        filter_upwards [hI.mem_nhds ht₀] with t ht
        exact (chart_mem (hfam.chart t ht) u).2
      exact (hasDerivAt_id t₀).congr_of_eventuallyEq hev
    rw [← fderiv_eq_inner_gradient]; exact h1.unique h2
  -- `D²r(γ', γ') = (r ∘ γ)''(t₀) - Dr(γ'') = 0`
  have hev : deriv (fun t => r (X t u)) =ᶠ[𝓝 t₀]
      fun t => fderiv ℝ r (X t u) (deriv (fun t => X t u) t) := by
    filter_upwards [hI.mem_nhds ht₀] with t ht
    have hrd : DifferentiableAt ℝ r (X t u) :=
      diffAt_of_smooth hV hrsm (chart_mem (hfam.chart t ht) u).1
    exact (hrd.hasFDerivAt.comp_hasDerivAt t (hγd t ht)).deriv
  have hc : HasDerivAt (fun t => fderiv ℝ r (X t u)) (fderiv ℝ (fderiv ℝ r) (X t₀ u) γ') t₀ :=
    hDd.hasFDerivAt.comp_hasDerivAt t₀ (hγd t₀ ht₀)
  have h2 := hc.clm_apply hdγd
  have hγγ : fderiv ℝ (fderiv ℝ r) (X t₀ u) γ' γ' = 0 := by
    have h3 := (fluxRemainder_curve hset hjet u).2
    rw [hev.deriv_eq, h2.deriv, fderiv_fluxRemainder hset hjet hy] at h3
    simpa using h3
  -- `E3 = T S₀ ⊕ ℝ γ'`
  have hdec : ∀ ξ, ∃ v, ξ = fderiv ℝ (X t₀) u v + inner ℝ (gradient s (X t₀ u)) ξ • γ' := by
    intro ξ
    obtain ⟨v, hv⟩ := exists_fderiv_eq hXd (hX.immersion u) hsd (fun u' => (chart_mem hX u').2)
      (hreg _ hy.1) (ξ := ξ - inner ℝ (gradient s (X t₀ u)) ξ • γ')
      (by rw [inner_sub_right, real_inner_smul_right, hs1]; ring)
    exact ⟨v, by rw [hv]; abel⟩
  have e1 : ∀ v', fderiv ℝ (fderiv ℝ r) (X t₀ u) γ' (fderiv ℝ (X t₀) u v') = 0 := fun v' => by
    rw [hsymm, htan]; simp
  have key : ∀ η, fderiv ℝ (fderiv ℝ r) (X t₀ u) γ' η = 0 := by
    intro η
    obtain ⟨v', hv'⟩ := hdec η
    rw [hv', map_add, map_smul, e1, hγγ]; simp
  ext1 ξ
  ext1 η
  obtain ⟨v, hv⟩ := hdec ξ
  rw [hv, map_add, map_smul, htan]
  simp [key]

end QS.JoinShear
