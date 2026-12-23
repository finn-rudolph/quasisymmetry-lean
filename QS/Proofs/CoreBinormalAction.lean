module

public import QS.Proofs.CoreBinormalSelected
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationSecond
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Action invariance of the tubes, the total pressure and its magnetic derivative.
On the core the action transports a unit normal to a vector with normal component 1. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}
variable {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    {t : ℝ}

theorem action_core (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hx : x ∈ Γ) (v : ℝ) : Φ v x ∈ Γ := by
  rw [← hC.orbit x hx]
  exact ⟨v, rfl⟩

theorem action_regular (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hx : x ∈ U \ Γ) (v : ℝ) : Φ v x ∈ U \ Γ := by
  rw [← hC.extended.regular.action.image_eq v]
  exact ⟨x, hx, rfl⟩

theorem action_inside (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hx : x ∈ inside U Γ s t) (v : ℝ) : Φ v x ∈ inside U Γ s t := by
  rcases hx with hx | ⟨hx, ht⟩
  · exact Or.inl (action_core hC hx v)
  · exact Or.inr ⟨action_regular hC hx v, (hC.extended.regular.label_invariant x hx v).le.trans ht⟩

theorem action_H (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (hx : x ∈ U) (v : ℝ) :
    totalPressure B p (Φ v x) = totalPressure B p x := by
  rw [totalPressure, totalPressure, hC.strength_invariant x hx v]
  congr 1
  by_cases h : x ∈ Γ
  · obtain ⟨p₀, hp₀⟩ := hC.axial.pressure_eq
    rw [hp₀ _ (action_core hC h v), hp₀ x h]
  · have hr : x ∈ U \ Γ := ⟨hx, h⟩
    have ht : s x ∈ I := by rw [← hF.label.image_eq]; exact ⟨x, hr, rfl⟩
    exact hF.label.pressure (s x) ht (Φ v x)
      ⟨action_regular hC hr v, hC.extended.regular.label_invariant x hr v⟩ x ⟨hr, rfl⟩

theorem smooth_action (ha : IsFreeCircleAction U Φ K) (hU : IsOpen U) (hx : x ∈ U) (v : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry Φ) (v,x) :=
  ha.smooth.contDiffAt ((isOpen_univ.prod hU).mem_nhds (mk_mem_prod (mem_univ _) hx))

theorem smooth_time_map (ha : IsFreeCircleAction U Φ K) (hU : IsOpen U)
    (hx : x ∈ U) (v : ℝ) : ContDiffAt ℝ ∞ (Φ v) x :=
  (smooth_action ha hU hx v).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem action_dH (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (hS : Setting W B K p)
    (hx : x ∈ U) (v : ℝ) (hv : Φ v x ∈ W) (w : E3) :
    fderiv ℝ (totalPressure B p) (Φ v x) (fderiv ℝ (Φ v) x w) =
      fderiv ℝ (totalPressure B p) x w := by
  have hU := hF.equilibrium.isOpen
  have hd := (smooth_time_map hC.extended.action hU hx v).differentiableAt (by simp)
  have he : (totalPressure B p) ∘ Φ v =ᶠ[𝓝 x] totalPressure B p :=
    eventually_of_mem (hU.mem_nhds hx) fun _ hy => action_H hF hC hy v
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hS.dH hv) hd] at hh
  exact congrArg (fun T => T w) hh

theorem action_drift (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (hS : Setting W B K p)
    (hx : x ∈ U) (v : ℝ) (hv : Φ v x ∈ W) :
    driftH B p (Φ v x) = driftH B p x := by
  have hh := action_dH hF hC hS hx v hv (B x)
  rw [hC.field_invariant x hx v] at hh
  exact hh

theorem Regime.action_normal (H : Regime U Γ s I W B K p Ψ o e r c)
    (hF : IsAngularFilling U Γ B p s I) (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hx : x ∈ Γ) (v : ℝ) :
    inner ℝ (inward o r (Φ v x)) (fderiv ℝ (Φ v) x (inward o r x)) = 1 := by
  have hv := action_core hC hx v
  have hc := H.pos
  have hr := H.circle.2.1
  have hh := action_dH hF hC H.setting (hF.axis.1 hx) v (H.incl hv) (inward o r x)
  rw [fderiv_eq_inner_gradient, fderiv_eq_inner_gradient,
    ((H.frame _ hx).normal hr).2.2, ((H.frame _ hv).normal hr).2.2,
    real_inner_smul_left, real_inner_smul_left, (H.plane hx).nn] at hh
  exact mul_left_cancel₀ (by positivity : c^2 * r ≠ 0) hh

end QS.CoreBinormal
