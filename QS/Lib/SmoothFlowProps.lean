module

public import QS.Lib.SmoothFlowGlobal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Further properties of flows (general ODE theory), for reuse in regular bands.

* `contDiffOn_infty_of_isFlow`: every flow of a smooth field on `(a, b) × N` is `C^∞` there.
* `IsFlow.add_time`: the group law `φ (t + s, x) = φ (t, φ (s, x))` where both sides are defined.
* `IsFlow.first_integral`: if `DF(y) (W y) = c` on `Ω`, then `F (φ (τ, x)) = F x + c τ` (e.g. a
  label `s` along `∇s / |∇s|²` with `c = 1`, or a quantity preserved by `W` with `c = 0`). -/

@[expose] public section

namespace QS.SmoothFlow

open Set Metric Filter
open scoped Topology ContDiff

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Every flow of a smooth field is smooth** on its domain `(a, b) × N`. -/
theorem contDiffOn_infty_of_isFlow [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {W : E → E} (hW : ContDiffOn ℝ ∞ W Ω) {φ : ℝ × E → E} {a b : ℝ}
    {N : Set E} (hN : IsOpen N) (hab : (0 : ℝ) ∈ Ioo a b) (hφ : IsFlow W Ω φ a b N) :
    ContDiffOn ℝ ∞ φ (Ioo a b ×ˢ N) :=
  contDiffOn_infty.mpr fun n => contDiffOn_of_isFlow n hΩ hW hN hab hφ

/-- **Group law** of a flow, where both sides are defined. -/
theorem IsFlow.add_time {Ω : Set E} {W : E → E} (hW1 : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x)
    {φ : ℝ × E → E} {a b : ℝ} (hab : (0 : ℝ) ∈ Ioo a b) {N : Set E} (hφ : IsFlow W Ω φ a b N)
    {x : E} (hx : x ∈ N) {s : ℝ} (hs : s ∈ Ioo a b) (hsN : φ (s, x) ∈ N) {t : ℝ}
    (ht : t ∈ Ioo a b) (hts : t + s ∈ Ioo a b) : φ (t + s, x) = φ (t, φ (s, x)) := by
  have hI0 : (0 : ℝ) ∈ Ioo (max a (a - s)) (min b (b - s)) :=
    ⟨max_lt hab.1 (by linarith [hs.1]), lt_min hab.2 (by linarith [hs.2])⟩
  have htI : t ∈ Ioo (max a (a - s)) (min b (b - s)) :=
    ⟨max_lt ht.1 (by linarith [hts.1]), lt_min ht.2 (by linarith [hts.2])⟩
  refine eqOn_Ioo_of_ode (f := fun τ => φ (τ + s, x)) (g := fun τ => φ (τ, φ (s, x))) hW1 hI0
    (fun τ hτ => ?_) (fun τ hτ => ?_) ?_ htI
  · have hτs : τ + s ∈ Ioo a b :=
      ⟨by linarith [hτ.1, le_max_right a (a - s)], by linarith [hτ.2, min_le_right b (b - s)]⟩
    obtain ⟨hm, hd⟩ := (hφ x hx).2 (τ + s) hτs
    exact ⟨hd.comp_add_const τ s, hm⟩
  · have hτ' : τ ∈ Ioo a b :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    obtain ⟨hm, hd⟩ := (hφ _ hsN).2 τ hτ'
    exact ⟨hd, hm⟩
  · simp only [zero_add, (hφ _ hsN).1]

/-- **First integrals.** If `F` has derivative `F' y` with `F' y (W y) = c` at every point of
`Ω`, then `F` grows at rate `c` along the flow. -/
theorem IsFlow.first_integral {Ω : Set E} {W : E → E} {φ : ℝ × E → E} {a b : ℝ} {N : Set E}
    (hφ : IsFlow W Ω φ a b N) (hab : (0 : ℝ) ∈ Ioo a b) {F : E → ℝ} {F' : E → E →L[ℝ] ℝ}
    {c : ℝ} (hF : ∀ y ∈ Ω, HasFDerivAt F (F' y) y) (hFc : ∀ y ∈ Ω, F' y (W y) = c)
    {x : E} (hx : x ∈ N) {τ : ℝ} (hτ : τ ∈ Ioo a b) : F (φ (τ, x)) = F x + c * τ := by
  have h0 : ∀ y ∈ (univ : Set ℝ), ContDiffAt ℝ 1 (fun _ : ℝ => (0 : ℝ)) y :=
    fun _ _ => contDiffAt_const
  have := eqOn_Ioo_of_ode (Ω := univ) (W := fun _ : ℝ => (0 : ℝ))
    (f := fun t => F (φ (t, x)) - c * t) (g := fun _ => F x) h0 hab (fun t ht => ?_)
    (fun t _ => ⟨hasDerivAt_const t _, trivial⟩) ?_ hτ
  · simp only at this
    linarith
  · obtain ⟨hm, hd⟩ := (hφ x hx).2 t ht
    have h1 := (hF _ hm).comp_hasDerivAt t hd
    have h2 := h1.sub ((hasDerivAt_id t).const_mul c)
    refine ⟨?_, trivial⟩
    convert h2 using 1
    · funext t'
      simp [Function.comp_def]
    · simp [hFc _ hm]
  · simp [(hφ x hx).1]

end QS.SmoothFlow
