module

public import QS.Defs.AngularAction
import QS.Lib.Vector3
import QS.Proofs.RegularActionReverse
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Changing action data off an open set, and reversing a primitive.

* `IsFreeCircleAction.congr`, `IsActionPrimitive.congr`, `IsRegularAngularAction.congr`: the
  predicates only see the data on the open set `V`.
* `IsActionPrimitive.reverse`: `(−K, C − Ψ)` is a primitive pair when `(K, Ψ)` is. -/

public section

namespace QS.CoreAction

open Set Filter Topology
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {I : Set ℝ}

theorem IsFreeCircleAction.mapsTo {Φ : ℝ → E3 → E3} {K : E3 → E3}
    (h : IsFreeCircleAction V Φ K) (v : ℝ) {x : E3} (hx : x ∈ V) : Φ v x ∈ V := by
  rw [← h.image_eq v]
  exact mem_image_of_mem _ hx

theorem IsFreeCircleAction.congr {Φ Φ' : ℝ → E3 → E3} {K K' : E3 → E3}
    (h : IsFreeCircleAction V Φ K) (hΦ : ∀ v : ℝ, EqOn (Φ' v) (Φ v) V) (hK : EqOn K' K V) :
    IsFreeCircleAction V Φ' K' where
  smooth := h.smooth.congr fun u hu => hΦ u.1 hu.2
  generator_smooth := h.generator_smooth.congr hK
  nonzero x hx := by rw [hK hx]; exact h.nonzero x hx
  image_eq v := by rw [(hΦ v).image_eq]; exact h.image_eq v
  zero x hx := by rw [hΦ 0 hx]; exact h.zero x hx
  add x hx v w := by
    rw [hΦ _ hx, hΦ w hx, hΦ v (IsFreeCircleAction.mapsTo h w hx)]
    exact h.add x hx v w
  free x hx v := by rw [hΦ v hx]; exact h.free x hx v
  velocity x hx v := by
    have hfun : (fun w => Φ' w x) = fun w => Φ w x := funext fun w => hΦ w hx
    rw [hfun, hΦ v hx, hK (IsFreeCircleAction.mapsTo h v hx)]
    exact h.velocity x hx v

theorem gradient_congr_of_isOpen {f g : E3 → ℝ} (hV : IsOpen V) (hfg : EqOn f g V) {x : E3}
    (hx : x ∈ V) : gradient f x = gradient g x := by
  simp only [gradient]
  rw [(hfg.eventuallyEq_of_mem (hV.mem_nhds hx)).fderiv_eq]

theorem IsActionPrimitive.congr {K K' : E3 → E3} {Ψ Ψ' : E3 → ℝ} (hV : IsOpen V)
    (h : IsActionPrimitive V B K Ψ) (hK : EqOn K' K V) (hΨ : EqOn Ψ' Ψ V) :
    IsActionPrimitive V B K' Ψ' where
  smooth := h.smooth.congr hΨ
  gradient_eq x hx := by
    rw [gradient_congr_of_isOpen hV hΨ hx, hK hx]
    exact h.gradient_eq x hx

theorem IsActionPrimitive.reverse {K : E3 → E3} {Ψ : E3 → ℝ} (h : IsActionPrimitive V B K Ψ)
    (C : ℝ) : IsActionPrimitive V B (-K) (fun x => C - Ψ x) where
  smooth := contDiffOn_const.sub h.smooth
  gradient_eq x hx := by
    rw [RegularAction.gradient_const_sub, h.gradient_eq x hx, Pi.neg_apply,
      RegularAction.cross_neg_right]

theorem hasAngularOrbit_congr {Φ Φ' : ℝ → E3 → E3} {K K' : E3 → E3} {X : ℝ × ℝ → E3}
    {M N : ℤ} {ε : ℝ} (hX : ∀ u, X u ∈ V) (hΦ : ∀ v : ℝ, EqOn (Φ' v) (Φ v) V)
    (hK : EqOn K' K V) (h : HasAngularOrbit Φ K X M N ε) : HasAngularOrbit Φ' K' X M N ε := by
  intro u
  obtain ⟨h1, h2⟩ := h u
  exact ⟨by rw [hK (hX u)]; exact h1, fun v => by rw [hΦ v (hX u)]; exact h2 v⟩

/-- The regular action conditions only see the data on the open set. -/
theorem IsRegularAngularAction.congr {Φ Φ' : ℝ → E3 → E3} {K K' : E3 → E3} {Ψ Ψ' : E3 → ℝ}
    {A a : ℝ → ℝ} (hV : IsOpen V) (h : IsRegularAngularAction V B s I Φ K Ψ A a)
    (hΦ : ∀ v : ℝ, EqOn (Φ' v) (Φ v) V) (hK : EqOn K' K V) (hΨ : EqOn Ψ' Ψ V) :
    IsRegularAngularAction V B s I Φ' K' Ψ' A a where
  action := IsFreeCircleAction.congr h.action hΦ hK
  orbit t ht X M N b hX := by
    obtain ⟨ε, hε, hO⟩ := h.orbit t ht X M N b hX
    have hXV : ∀ u, X u ∈ V := fun u => by
      have : X u ∈ Set.range X := mem_range_self u
      rw [hX.1.range_eq] at this
      exact this.1
    exact ⟨ε, hε, hasAngularOrbit_congr hXV hΦ hK hO⟩
  orientation D hD X hX M N hph := by
    obtain ⟨ε, hε, hO⟩ := h.orientation D hD X hX M N hph
    refine ⟨ε, hε, fun t ht => ?_⟩
    have hXV : ∀ u, X t u ∈ V := fun u => by
      have : X t u ∈ Set.range (X t) := mem_range_self u
      rw [(hX.chart t ht).range_eq] at this
      exact this.1
    exact hasAngularOrbit_congr hXV hΦ hK (hO t ht)
  label_invariant x hx v := by rw [hΦ v hx]; exact h.label_invariant x hx v
  strength_invariant x hx v := by rw [hΦ v hx]; exact h.strength_invariant x hx v
  field_invariant x hx v := by
    rw [((hΦ v).eventuallyEq_of_mem (hV.mem_nhds hx)).fderiv_eq, hΦ v hx]
    exact h.field_invariant x hx v
  volume_invariant x hx v := by
    rw [((hΦ v).eventuallyEq_of_mem (hV.mem_nhds hx)).fderiv_eq]
    exact h.volume_invariant x hx v
  tangent x hx := by rw [hK hx]; exact h.tangent x hx
  strength_deriv x hx := by rw [hK hx]; exact h.strength_deriv x hx
  commute x hx := by
    rw [(hK.eventuallyEq_of_mem (hV.mem_nhds hx)).lieBracket_vectorField_eq EventuallyEq.rfl]
    exact h.commute x hx
  solenoidal x hx := by
    rw [divergence_congr (hK.eventuallyEq_of_mem (hV.mem_nhds hx))]
    exact h.solenoidal x hx
  pairing_smooth := h.pairing_smooth
  speed_smooth := h.speed_smooth
  no_common_zero := h.no_common_zero
  primitive := IsActionPrimitive.congr hV h.primitive hK hΨ
  radial := by
    obtain ⟨ψ, hψ, hd, hΨr⟩ := h.radial
    exact ⟨ψ, hψ, hd, fun x hx => (hΨ hx).trans (hΨr x hx)⟩
  pairing x hx := by
    simp only [angularPairing] at h ⊢
    rw [hK hx]
    exact h.pairing x hx
  speed x hx := by rw [gradient_congr_of_isOpen hV hΨ hx]; exact h.speed x hx
  decomposition x hx := by rw [hK hx]; exact h.decomposition x hx

end QS.CoreAction
