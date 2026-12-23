module

public import QS.Defs.CoreAction
import QS.Lib.Vector3
import QS.Lib.SmoothFlowBasic
import QS.Lib.SmoothFlowProps
import QS.Proofs.AxialStrength
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.AxialStrengthCurve
import QS.Proofs.AxialStrengthCore
import QS.Proofs.CoreActionCongr
import QS.Proofs.CoreActionDense
import QS.Proofs.CoreActionAxis
import QS.Proofs.CoreActionRatio
import QS.Proofs.CoreActionNormal
import QS.Proofs.CoreActionPeriod
import QS.Proofs.CoreActionPrimitive
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The extension of the action.

* `normalized_generator` (`CoreActionNormal`): with the smooth ratio primitive `ρ`, the field
  `V = (B + ∇ρ × B)/F` is smooth near the core and `K = A(s) V` off it; on the core `V = B/F`.
* `contDiffOn_glue`: `K' = Ã V` near the core and `K` off it is smooth on the solid.
* `isFreeCircleAction_of_axis`: the action off the core and the reparametrized axis on it form a
  smooth free action with generator `K'`, when `K' = c B` on the axis and `2π|c| = L`
  (smoothness by `contDiffOn_infty_of_isFlow`).
* `exists_core_extension`: the extension of action, generator and primitive, from
  `exists_core_ratio_primitive` (`CoreActionRatio`), `exists_core_pairing_extension`
  (`CoreActionPeriod`) and the extension across a curve `exists_label_function_extension`
  (`CoreActionPrimitive`). -/

public section

namespace QS.CoreAction

open Set Filter Topology
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-! ### Gluing along the core (`glue_of_mem`, `glue_of_not_mem` in `CoreActionPrimitive`) -/

/-- A field equal to `K` off the core and to a smooth `W` near it is smooth on the solid. -/
theorem contDiffOn_glue (hF : IsAngularFilling U Γ B p s I)
    (hR : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) {N : Set E3} (hN : IsOpen N)
    (hΓN : Γ ⊆ N) {W : E3 → E3} (hW : ContDiffOn ℝ ∞ W N) (hKW : ∀ y ∈ N \ Γ, K y = W y) :
    ContDiffOn ℝ ∞ (Γ.indicator W + Γᶜ.indicator K) U := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hyΓ : y ∈ Γ
  · have hev : (Γ.indicator W + Γᶜ.indicator K) =ᶠ[𝓝 y] W := by
      filter_upwards [hN.mem_nhds (hΓN hyΓ)] with z hz
      by_cases hzΓ : z ∈ Γ
      · exact glue_of_mem hzΓ
      · rw [glue_of_not_mem hzΓ, hKW z ⟨hz, hzΓ⟩]
    exact (hW.contDiffAt (hN.mem_nhds (hΓN hyΓ))).congr_of_eventuallyEq hev
  · have hV := isOpen_diff_core hF
    have hev : (Γ.indicator W + Γᶜ.indicator K) =ᶠ[𝓝 y] K := by
      filter_upwards [hV.mem_nhds ⟨hy, hyΓ⟩] with z hz
      exact glue_of_not_mem hz.2
    exact (hR.action.generator_smooth.contDiffAt (hV.mem_nhds ⟨hy, hyΓ⟩)).congr_of_eventuallyEq hev

/-! ### The extended action -/

/-- On the axis, time `c v` along `B` returns exactly when `v ∈ 2πℤ`, if `2π|c| = L`. -/
theorem axis_return {γ : ℝ → E3} {L c : ℝ} (hγ : IsClosedCurve γ L)
    (hc : 2 * Real.pi * |c| = L) (t v : ℝ) : γ (t + c * v) = γ t ↔ SameAngle v 0 := by
  have hL := hγ.period_pos
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [abs_zero, mul_zero] at hc
    linarith
  constructor
  · intro hv
    obtain ⟨k, hk⟩ := Axial.closedCurve_exists_int_of_eq hγ hv
    have h1 : c * v = k * (2 * Real.pi * |c|) := by rw [hc]; linarith
    rcases abs_cases c with ⟨hca, -⟩ | ⟨hca, -⟩
    · refine ⟨k, ?_⟩
      rw [sub_zero]
      apply mul_left_cancel₀ hc0
      rw [h1, hca]
      ring
    · refine ⟨-k, ?_⟩
      rw [sub_zero]
      apply mul_left_cancel₀ hc0
      rw [h1, hca]
      push_cast
      ring
  · rintro ⟨k, hk⟩
    rw [sub_zero] at hk
    rw [hk]
    rcases abs_cases c with ⟨hca, -⟩ | ⟨hca, -⟩
    · have : c * (k * (2 * Real.pi)) = (k : ℤ) * L := by rw [← hc, hca]; ring
      rw [this, hγ.periodic.int_mul k t]
    · have : c * (k * (2 * Real.pi)) = ((-k : ℤ) : ℝ) * L := by rw [← hc, hca]; push_cast; ring
      rw [this, hγ.periodic.int_mul (-k) t]

/-- The action off the core and the reparametrized axis on it form a smooth free circle action on
the solid with generator `K'`. -/
theorem isFreeCircleAction_of_axis (hF : IsAngularFilling U Γ B p s I)
    (hA : IsFreeCircleAction (U \ Γ) Φ K) {K' : E3 → E3} (hK's : ContDiffOn ℝ ∞ K' U)
    (hK'K : EqOn K' K (U \ Γ)) {γ : ℝ → E3} {L c : ℝ} (hγ : IsClosedCurve γ L)
    (hrange : range γ = Γ) (hder : ∀ t, deriv γ t = B (γ t)) (hc : 2 * Real.pi * |c| = L)
    (hK'Γ : ∀ y ∈ Γ, K' y = c • B y) :
    IsFreeCircleAction U
      (fun v => Γ.indicator (fun y => γ (Classical.epsilon (fun t => γ t = y) + c * v)) +
        Γᶜ.indicator (Φ v)) K' := by
  have hU := isOpen_solid hF
  have hΓU : Γ ⊆ U := hF.axis.1
  have hL := hγ.period_pos
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [abs_zero, mul_zero] at hc
    linarith
  set θ : E3 → ℝ := fun y => Classical.epsilon (fun t => γ t = y) with hθdef
  have hθ : ∀ y ∈ Γ, γ (θ y) = y := by
    intro y hy
    rw [← hrange] at hy
    exact Classical.epsilon_spec hy
  have hmem : ∀ t, γ t ∈ Γ := fun t => hrange ▸ mem_range_self t
  set Φ' : ℝ → E3 → E3 := fun v => Γ.indicator (fun y => γ (θ y + c * v)) + Γᶜ.indicator (Φ v)
    with hΦ'
  have hΦ'Γ : ∀ v, ∀ y ∈ Γ, Φ' v y = γ (θ y + c * v) := fun v y hy => glue_of_mem hy
  have hΦ'V : ∀ v, ∀ y, y ∉ Γ → Φ' v y = Φ v y := fun v y hy => glue_of_not_mem hy
  have hmapsV : ∀ v, ∀ y ∈ U \ Γ, Φ' v y ∈ U \ Γ := fun v y hy => by
    rw [hΦ'V v y hy.2]; exact IsFreeCircleAction.mapsTo hA v hy
  have hmaps : ∀ v, ∀ y ∈ U, Φ' v y ∈ U := fun v y hy => by
    by_cases hyΓ : y ∈ Γ
    · rw [hΦ'Γ v y hyΓ]; exact hΓU (hmem _)
    · exact (hmapsV v y ⟨hy, hyΓ⟩).1
  have hzero : ∀ y ∈ U, Φ' 0 y = y := fun y hy => by
    by_cases hyΓ : y ∈ Γ
    · rw [hΦ'Γ 0 y hyΓ, mul_zero, add_zero, hθ y hyΓ]
    · rw [hΦ'V 0 y hyΓ, hA.zero y ⟨hy, hyΓ⟩]
  have hadd : ∀ y ∈ U, ∀ v w : ℝ, Φ' (v + w) y = Φ' v (Φ' w y) := fun y hy v w => by
    by_cases hyΓ : y ∈ Γ
    · rw [hΦ'Γ _ y hyΓ, hΦ'Γ w y hyΓ, hΦ'Γ v _ (hmem _)]
      obtain ⟨k, hk⟩ := Axial.closedCurve_exists_int_of_eq hγ (hθ _ (hmem (θ y + c * w)))
      have : θ (γ (θ y + c * w)) + c * v = (θ y + c * (v + w)) + k * L := by linarith
      rw [this, hγ.periodic.int_mul k]
    · rw [hΦ'V _ y hyΓ, hΦ'V w y hyΓ,
        hΦ'V v _ (IsFreeCircleAction.mapsTo hA w ⟨hy, hyΓ⟩).2]
      exact hA.add y ⟨hy, hyΓ⟩ v w
  have hvel : ∀ y ∈ U, ∀ v : ℝ, HasDerivAt (fun w => Φ' w y) (K' (Φ' v y)) v := by
    intro y hy v
    by_cases hyΓ : y ∈ Γ
    · have hfun : (fun w => Φ' w y) = fun w => γ (θ y + c * w) :=
        funext fun w => hΦ'Γ w y hyΓ
      rw [hfun, hΦ'Γ v y hyΓ, hK'Γ _ (hmem _), ← hder]
      have h1 : HasDerivAt (fun w : ℝ => θ y + c * w) c v := by
        simpa using ((hasDerivAt_id v).const_mul c).const_add (θ y)
      exact ((hγ.contDiff.differentiable one_ne_zero (θ y + c * v)).hasDerivAt).scomp v h1
    · have hfun : (fun w => Φ' w y) = fun w => Φ w y := funext fun w => hΦ'V w y hyΓ
      rw [hfun, hΦ'V v y hyΓ, hK'K (IsFreeCircleAction.mapsTo hA v ⟨hy, hyΓ⟩)]
      exact hA.velocity y ⟨hy, hyΓ⟩ v
  have hsmooth : ContDiffOn ℝ ∞ (Function.uncurry Φ') (univ ×ˢ U) := by
    refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |q.1|
    have hab : (0 : ℝ) ∈ Ioo (-(n : ℝ)) n := ⟨by
      have := abs_nonneg q.1; linarith, by have := abs_nonneg q.1; linarith⟩
    have hflow : SmoothFlow.IsFlow K' U (Function.uncurry Φ') (-(n : ℝ)) n U :=
      fun y hy => ⟨hzero y hy, fun τ _ => ⟨hmaps τ y hy, hvel y hy τ⟩⟩
    refine ⟨Ioo (-(n : ℝ)) n ×ˢ univ, isOpen_Ioo.prod isOpen_univ,
      ⟨⟨by linarith [neg_abs_le q.1], by linarith [le_abs_self q.1]⟩, trivial⟩, ?_⟩
    exact (SmoothFlow.contDiffOn_infty_of_isFlow hU hK's hU hab hflow).mono
      fun r hr => ⟨hr.2.1, hr.1.2⟩
  exact
    { smooth := hsmooth
      generator_smooth := hK's
      nonzero := fun y hy => by
        by_cases hyΓ : y ∈ Γ
        · rw [hK'Γ y hyΓ]
          exact smul_ne_zero hc0 (hF.equilibrium.nonzero y hy)
        · rw [hK'K ⟨hy, hyΓ⟩]
          exact hA.nonzero y ⟨hy, hyΓ⟩
      image_eq := fun v => by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact hmaps v z hz
        · intro hy
          refine ⟨Φ' (-v) y, hmaps (-v) y hy, ?_⟩
          rw [← hadd y hy, add_neg_cancel, hzero y hy]
      zero := hzero
      add := hadd
      free := fun y hy v => by
        by_cases hyΓ : y ∈ Γ
        · rw [hΦ'Γ v y hyΓ]
          have := axis_return hγ hc (θ y) v
          rw [hθ y hyΓ] at this
          exact this
        · rw [hΦ'V v y hyΓ]
          exact hA.free y ⟨hy, hyΓ⟩ v
      velocity := hvel }

/-! ### The extension -/

/-- The given action, generator and primitive extend smoothly across the core: a free action of
period `2π` on `U` with generator `K'`, and a primitive `Ψ'` of `B × K'` on `U`. -/
theorem exists_core_extension :
    ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
      IsAngularFilling U Γ B p s I →
        ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
          IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a →
            ∃ (Φ' : ℝ → E3 → E3) (K' : E3 → E3) (Ψ' : E3 → ℝ),
              (∀ v : ℝ, Set.EqOn (Φ' v) (Φ v) (U \ Γ)) ∧ Set.EqOn K' K (U \ Γ) ∧
                Set.EqOn Ψ' Ψ (U \ Γ) ∧ IsFreeCircleAction U Φ' K' ∧
                  IsActionPrimitive U B K' Ψ' := by
  intro U Γ B p s I hF Φ K Ψ A a hR
  have hU := isOpen_solid hF
  have hV := isOpen_diff_core hF
  obtain ⟨⟨F₀, hax⟩, -⟩ := QS.AxialStrength.proof U Γ B p s I hF Φ K Ψ A a hR
  obtain ⟨N₁, ρ, R, hN₁, hΓN₁, hN₁U, hρ, hρR⟩ :=
    exists_core_ratio_primitive hF hR
  obtain ⟨N₂, Ã, hN₂, hΓN₂, -, hÃ, hÃA, γ, L, hγ, hrange, hder, hnorm⟩ :=
    exists_core_pairing_extension hF hR
  have hNo : IsOpen (N₁ ∩ N₂) := hN₁.inter hN₂
  have hΓN : Γ ⊆ N₁ ∩ N₂ := subset_inter hΓN₁ hΓN₂
  obtain ⟨hVs, hKV, hVΓ⟩ := normalized_generator hF hR hN₁ hΓN₁ hN₁U hρ hρR
  -- the glued generator `K' = Ã V` near the core
  set W : E3 → E3 := fun y =>
    Ã y • ((strengthSq B y)⁻¹ • (B y + cross (gradient ρ y) (B y))) with hW
  have hWs : ContDiffOn ℝ ∞ W (N₁ ∩ N₂) :=
    (hÃ.mono inter_subset_right).smul (hVs.mono inter_subset_left)
  have hKW : ∀ y ∈ (N₁ ∩ N₂) \ Γ, K y = W y := fun y hy => by
    rw [hKV y ⟨hy.1.1, hy.2⟩, hW]
    simp only
    rw [hÃA y ⟨hy.1.2, hy.2⟩]
  have hK's : ContDiffOn ℝ ∞ (Γ.indicator W + Γᶜ.indicator K) U :=
    contDiffOn_glue hF hR hNo hΓN hWs hKW
  have hK'K : EqOn (Γ.indicator W + Γᶜ.indicator K) K (U \ Γ) := fun y hy =>
    glue_of_not_mem hy.2
  -- constants on the core
  have hx₀ : γ 0 ∈ Γ := hrange ▸ mem_range_self 0
  have hÃc : ∀ x ∈ Γ, Ã x = Ã (γ 0) := fun x hx =>
    eq_on_core_of_factor' hF hN₂ hΓN₂ hÃ.continuousOn hÃA x hx (γ 0) hx₀
  have hK'Γ : ∀ y ∈ Γ, (Γ.indicator W + Γᶜ.indicator K) y = (Ã (γ 0) / F₀) • B y := by
    intro y hy
    rw [glue_of_mem hy, hW]
    simp only
    rw [hVΓ y hy, hÃc y hy, hax.strength_eq y hy, smul_smul, div_eq_mul_inv]
  have hc : 2 * Real.pi * |Ã (γ 0) / F₀| = L := by
    have h1 := hnorm (γ 0) hx₀
    rw [hax.strength_eq (γ 0) hx₀] at h1
    rw [abs_div, abs_of_pos hax.positive, ← mul_div_assoc, h1]
    field_simp [hax.positive.ne']
  have hA' := isFreeCircleAction_of_axis hF hR.action hK's hK'K hγ hrange hder hc hK'Γ
  -- the primitive
  have hdfs : ContDiffOn ℝ ∞ (fun y => Ã y • fderiv ℝ ρ y) (N₁ ∩ N₂) :=
    (hÃ.mono inter_subset_right).smul
      ((hρ.fderiv_of_isOpen hN₁ (by simp)).mono inter_subset_left)
  have hdf : ∀ y ∈ (N₁ ∩ N₂) \ Γ, fderiv ℝ Ψ y = Ã y • fderiv ℝ ρ y := by
    intro y hy
    have hy1 : y ∈ N₁ \ Γ := ⟨hy.1.1, hy.2⟩
    rw [fderiv_primitive_eq hR y ⟨hN₁U hy.1.1, hy.2⟩,
      ratio_fderiv hF hN₁ hN₁U hρR y hy1, hÃA y ⟨hy.1.2, hy.2⟩, smul_smul,
      mul_div_cancel₀ _ (hρR y hy1).1]
  obtain ⟨Ψ', hΨ's, hΨ'Ψ⟩ := exists_label_function_extension hF hR.primitive.smooth hNo hΓN
    (inter_subset_left.trans hN₁U) hdfs hdf
  have hP' : IsActionPrimitive U B (Γ.indicator W + Γᶜ.indicator K) Ψ' := by
    refine ⟨hΨ's, fun x hx => ?_⟩
    refine eqOn_of_eqOn_diff hF (f := gradient Ψ')
      (g := fun y => cross (B y) ((Γ.indicator W + Γᶜ.indicator K) y))
      (contDiffOn_gradient hΨ's hU).continuousOn
      (contDiffOn_cross (field_contDiffOn hF) hK's).continuousOn (fun y hy => ?_) hx
    simp only
    rw [gradient_congr_of_isOpen hV hΨ'Ψ hy, hR.primitive.gradient_eq y hy, hK'K hy]
  exact ⟨_, _, Ψ', fun v y hy => glue_of_not_mem hy.2, hK'K, hΨ'Ψ, hA', hP'⟩

end QS.CoreAction
