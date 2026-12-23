module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Functions on `E3` all of whose derivatives vanish at a point (value included):
products with a smooth function, derivatives, directional derivatives along a smooth field,
and the pull-back along a smooth curve through the point. -/

public section

namespace QS.FlatJet

open Set Filter Topology
open scoped ContDiff

variable {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- All derivatives of `f` at `x`, the value included, vanish. -/
def Flat (f : E3 → F) (x : E3) : Prop := ∀ n : ℕ, iteratedFDeriv ℝ n f x = 0

variable {f g : E3 → F} {x : E3}

theorem Flat.value (h : Flat f x) : f x = 0 := by
  have := congrArg (fun L => L (Fin.elim0 : Fin 0 → E3)) (h 0)
  simpa only [iteratedFDeriv_zero_apply, zero_apply] using this

theorem Flat.congr (h : Flat f x) (hfg : f =ᶠ[𝓝 x] g) : Flat g x := fun n => by
  rw [← (hfg.iteratedFDeriv ℝ n).eq_of_nhds]; exact h n

theorem flat_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (h : ∀ n : ℕ, iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x) : Flat (f - g) x := fun n => by
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hg.of_le (by simp)), h n, sub_self]

theorem Flat.fderiv_flat (h : Flat f x) : Flat (_root_.fderiv ℝ f) x := fun n => by
  rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, h (n + 1), norm_zero]

/-- A bilinear expression with one flat factor is flat. -/
theorem Flat.bilinear (B : F →L[ℝ] G →L[ℝ] H) {k : E3 → G} (h : Flat f x)
    (hf : ContDiffAt ℝ ∞ f x) (hk : ContDiffAt ℝ ∞ k x) :
    Flat (fun y => B (f y) (k y)) x := by
  intro n
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨v, hv, hkv⟩ := hk.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hu hv)
  have hb := B.norm_iteratedFDerivWithin_le_of_bilinear (hfu.mono fun y hy => (hWsub hy).1)
    (hkv.mono fun y hy => (hWsub hy).2) hWo.uniqueDiffOn hxW (n := n) le_rfl
  have hz : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f W x‖ *
      ‖iteratedFDerivWithin ℝ (n - i) k W x‖ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [iteratedFDerivWithin_of_isOpen i hWo hxW, h i, norm_zero, mul_zero, zero_mul]
  rw [hz, mul_zero, iteratedFDerivWithin_of_isOpen n hWo hxW] at hb
  exact norm_le_zero_iff.1 hb

/-- The derivative of a flat function along a smooth field is flat. -/
theorem Flat.along {W : E3 → E3} (h : Flat f x) (hf : ContDiffAt ℝ ∞ f x)
    (hW : ContDiffAt ℝ ∞ W x) : Flat (fun y => fderiv ℝ f y (W y)) x :=
  h.fderiv_flat.bilinear (ContinuousLinearMap.id ℝ (E3 →L[ℝ] F))
    (hf.fderiv_right (m := ∞) (by simp)) hW

/-- A bilinear expression on the line whose first factor has vanishing derivatives up to
order `m` at `t₀` has vanishing `m`-th derivative there. -/
theorem bilinear_line (B : F →L[ℝ] G →L[ℝ] H) {f₁ : ℝ → F} {f₂ : ℝ → G} {t₀ : ℝ}
    (h₁ : ContDiffAt ℝ ∞ f₁ t₀) (h₂ : ContDiffAt ℝ ∞ f₂ t₀) (m : ℕ)
    (hz : ∀ i ≤ m, iteratedDeriv i f₁ t₀ = 0) :
    iteratedDeriv m (fun t => B (f₁ t) (f₂ t)) t₀ = 0 := by
  obtain ⟨u, hu, hfu⟩ := h₁.contDiffOn (m := m) (by simp) (by simp)
  obtain ⟨v, hv, hkv⟩ := h₂.contDiffOn (m := m) (by simp) (by simp)
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hu hv)
  have hb := B.norm_iteratedFDerivWithin_le_of_bilinear (hfu.mono fun y hy => (hWsub hy).1)
    (hkv.mono fun y hy => (hWsub hy).2) hWo.uniqueDiffOn hxW (n := m) le_rfl
  have hzero : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i f₁ W t₀‖ * ‖iteratedFDerivWithin ℝ (m - i) f₂ W t₀‖ = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [iteratedFDerivWithin_of_isOpen i hWo hxW, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      hz i (by omega), norm_zero, mul_zero, zero_mul]
  rw [hzero, mul_zero, iteratedFDerivWithin_of_isOpen m hWo hxW,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hb
  exact norm_le_zero_iff.1 hb

/-- **Pull-back along a curve.** A function flat at `γ t₀` composed with a smooth curve has
vanishing derivatives of all orders at `t₀`. -/
theorem comp_curve {γ : ℝ → E3} {t₀ : ℝ} (hγ : ContDiffAt ℝ ∞ γ t₀) (m : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E3 → F),
      ContDiffAt ℝ ∞ φ (γ t₀) → Flat φ (γ t₀) → ∀ i ≤ m, iteratedDeriv i (φ ∘ γ) t₀ = 0 := by
  induction m with
  | zero =>
    intro F _ _ φ _ hφ i hi
    obtain rfl : i = 0 := by omega
    simpa using hφ.value
  | succ m ih =>
    intro F _ _ φ hφc hφ i hi
    rcases Nat.lt_or_ge i (m + 1) with hi' | hi'
    · exact ih F φ hφc hφ i (by omega)
    obtain rfl : i = m + 1 := by omega
    have hφ1 : ContDiffAt ℝ ∞ (fderiv ℝ φ) (γ t₀) := hφc.fderiv_right (m := ∞) (by simp)
    have hf₁ : ContDiffAt ℝ ∞ (fun t => fderiv ℝ φ (γ t)) t₀ := hφ1.comp t₀ hγ
    have hf₂ : ContDiffAt ℝ ∞ (fun t => fderiv ℝ γ t 1) t₀ :=
      (hγ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    -- `(φ ∘ γ)' = Dφ(γ) γ'` near `t₀`
    have e1 : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ 1 φ (γ t) :=
      hγ.continuousAt.tendsto.eventually ((hφc.of_le (by simp)).eventually (by simp))
    have e2 : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ 1 γ t := (hγ.of_le (by simp)).eventually (by simp)
    have hev : deriv (φ ∘ γ) =ᶠ[𝓝 t₀] fun t =>
        (ContinuousLinearMap.id ℝ (E3 →L[ℝ] F)) (fderiv ℝ φ (γ t)) (fderiv ℝ γ t 1) := by
      filter_upwards [e1, e2] with t h1 h2
      exact fderiv_comp_deriv t (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))
    rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq m hev]
    refine bilinear_line _ hf₁ hf₂ m fun i hi => ?_
    exact ih (E3 →L[ℝ] F) (fderiv ℝ φ) hφ1 hφ.fderiv_flat i hi

end QS.FlatJet
