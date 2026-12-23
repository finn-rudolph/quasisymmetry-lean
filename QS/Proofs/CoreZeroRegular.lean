module

public import QS.Proofs.CoreZeroLimit
public import QS.Proofs.CoreZeroTransport
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Derivative bounds that use only smoothness at the core. The slots u, v may change with the
sample but stay bounded. -/

public section

namespace QS.CoreZero.Background

open Filter Asymptotics Topology Set
open scoped ContDiff

variable {b : Background} {p : ℕ → E3} {W : Set E3}
  {u v : ℕ → E3} {r : Amplitudes}

theorem slot_le (h : (b.trial p r).transverse u) (j : ℕ) : ‖u j‖ ≤ 1 := by
  rcases h with rfl | rfl
  · exact norm_normal _ _
  · exact norm_binormal _ _

theorem Critical.apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : b.Critical W p) {f : E3 → E3 →L[ℝ] E}
    (hf : ∀ x ∈ b.Γ, ContinuousAt f x) (hu : ∀ j, ‖u j‖ ≤ 1) :
    (fun j => f (p j) (u j)) =O[atTop] (1 : Scalar) := by
  obtain ⟨C, hC⟩ := h.bound_core hf
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with j hj
  rw [Pi.one_apply, norm_one, mul_one]
  exact ((f _).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hu j)).trans hj)

theorem Critical.apply₂ (h : b.Critical W p) {f : E3 → E3 →L[ℝ] E3 →L[ℝ] ℂ}
    (hf : ∀ x ∈ b.Γ, ContinuousAt f x) (hu : ∀ j, ‖u j‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    (fun j => f (p j) (u j) (v j)) =O[atTop] (1 : Scalar) := by
  refine IsBigO.trans (g := fun j => f (p j) (u j)) (IsBigO.of_bound' ?_) (h.apply hf hu)
  exact Eventually.of_forall fun j => ((f _ _).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hv j))

theorem Critical.apply_diff (h : b.Critical W p) {f : Form}
    (hf : ∀ x ∈ b.Γ, ContDiffAt ℝ ∞ f x) (hu : ∀ j, ‖u j‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    (fun j => fderiv ℝ (fun y => f y (u j)) (p j) (v j)) =O[atTop] (1 : Scalar) := by
  have he := h.near (P := fun y => ContDiffAt ℝ 1 f y) fun x hx =>
    ((hf x hx).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hd : ∀ x ∈ b.Γ, ContinuousAt (fderiv ℝ f) x :=
    fun x hx => ((hf x hx).fderiv_right (m := 1) (by simp)).continuousAt
  refine IsBigO.trans (g := fun j => fderiv ℝ f (p j) (v j) (u j))
    (IsBigO.of_bound' ?_) (h.apply₂ hd hv hu)
  filter_upwards [he] with j hj
  rw [fderiv_clm_apply (hj.differentiableAt (by simp)) (differentiableAt_const _)]
  simp

theorem Critical.shear_y (h : b.Critical W p) (hu : (b.trial p r).transverse u) :
    (b.trial p r).y u =O[atTop] (1 : Scalar) :=
  h.apply (f := fderiv ℝ (shear b.B))
    (fun _ hx => ((smooth_shear hx).fderiv_right (m := ∞) (by simp)).continuousAt)
    (slot_le hu)

theorem Critical.shear_m (h : b.Critical W p) (hu : (b.trial p r).transverse u) :
    (b.trial p r).m u =O[atTop] (1 : Scalar) :=
  h.apply_diff (f := fderiv ℝ (shear b.B)) (v := (b.trial p r).L)
    (fun _ hx => (smooth_shear hx).fderiv_right (m := ∞) (by simp)) (slot_le hu)
    (fun _ => norm_binormal _ _)

theorem Critical.principal_curl (h : b.Critical W p) {Ω : Form}
    (hc : ∀ x ∈ b.Γ, ContDiffAt ℝ ∞ Ω x) :
    (b.trial p r).nl (fun _ => Ω) =O[atTop] (1 : Scalar) := by
  have hd : ∀ x ∈ b.Γ, ContinuousAt (fderiv ℝ Ω) x :=
    fun _ hx => ((hc _ hx).fderiv_right (m := ∞) (by simp)).continuousAt
  have hn : ∀ j, ‖(b.trial p r).N j‖ ≤ 1 := fun _ => norm_normal _ _
  have hl : ∀ j, ‖(b.trial p r).L j‖ ≤ 1 := fun _ => norm_binormal _ _
  exact Scale.sub (h.apply₂ hd hn hl) (h.apply₂ hd hl hn)

end QS.CoreZero.Background
