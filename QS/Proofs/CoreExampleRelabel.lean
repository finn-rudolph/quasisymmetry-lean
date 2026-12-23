module

public import QS.Defs.AngularAction
public import QS.Defs.Filling
public import QS.Proofs.RotationExampleOrbit
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Lib.Vector3

/-! Monotone relabeling of a filling and of its action data (`statements/CoreActionExtension.md`,
Witness: the label `s²` on `(0, 1/16)`).

`IsRelabel I J f g f' g'`: `f : I → J` is a smooth increasing bijection with smooth inverse `g`
and derivatives `f'`, `g'`. Then

* `rep_scale`: a primitive representation for `s` on a level is one for any label whose gradient
  is a nonzero constant multiple of `∇s` on that level (the second Boozer row is divided by it);
* `filling_relabel`: an angular filling with label `s` on `I` is one with label `f ∘ s` on `J`;
* `regularAction_relabel`, `extendedAction_relabel`: action data with profiles `A`, `a` in `s`
  are action data in `f ∘ s` with profiles `A ∘ g` and `(a ∘ g) g'`. -/

@[expose] public section

namespace QS.CoreExample

open scoped ContDiff

/-- A smooth increasing relabeling `f : I → J` with smooth inverse `g`. -/
structure IsRelabel (I J : Set ℝ) (f g f' g' : ℝ → ℝ) : Prop where
  maps_to : ∀ t ∈ I, f t ∈ J
  inv_mem : ∀ t ∈ J, g t ∈ I
  left_inv : ∀ t ∈ I, g (f t) = t
  right_inv : ∀ t ∈ J, f (g t) = t
  mono : StrictMonoOn f I
  f_smooth : ContDiffOn ℝ ∞ f I
  g_smooth : ContDiffOn ℝ ∞ g J
  f_deriv : ∀ t ∈ I, HasDerivAt f (f' t) t
  g_deriv : ∀ t ∈ J, HasDerivAt g (g' t) t
  deriv_mul : ∀ t ∈ I, f' t * g' (f t) = 1

variable {I J : Set ℝ} {f g f' g' : ℝ → ℝ}

theorem IsRelabel.f'_ne (h : IsRelabel I J f g f' g') {t : ℝ} (ht : t ∈ I) : f' t ≠ 0 :=
  left_ne_zero_of_mul_eq_one (h.deriv_mul t ht)

theorem IsRelabel.g'_ne (h : IsRelabel I J f g f' g') {t : ℝ} (ht : t ∈ J) : g' t ≠ 0 := by
  have := h.deriv_mul (g t) (h.inv_mem t ht)
  rw [h.right_inv t ht] at this
  exact right_ne_zero_of_mul_eq_one this

/-! ### Calculus of a relabeled function -/

theorem hasFDerivAt_comp_real {f : ℝ → ℝ} {s : E3 → ℝ} {x : E3} {c : ℝ}
    (hf : HasDerivAt f c (s x)) (hs : DifferentiableAt ℝ s x) :
    HasFDerivAt (fun y => f (s y)) (c • fderiv ℝ s x) x := by
  have := hf.comp_hasFDerivAt x hs.hasFDerivAt
  simpa [Function.comp_def] using this

theorem gradient_comp_real {f : ℝ → ℝ} {s : E3 → ℝ} {x : E3} {c : ℝ}
    (hf : HasDerivAt f c (s x)) (hs : DifferentiableAt ℝ s x) :
    gradient (fun y => f (s y)) x = c • gradient s x := by
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  rw [map_smulₛₗ, toDual_gradient]
  simpa using hasFDerivAt_comp_real hf hs

theorem fderiv_comp_real_apply {f : ℝ → ℝ} {s : E3 → ℝ} {x : E3} {c : ℝ}
    (hf : HasDerivAt f c (s x)) (hs : DifferentiableAt ℝ s x) (w : E3) :
    fderiv ℝ (fun y => f (s y)) x w = c * fderiv ℝ s x w := by
  rw [(hasFDerivAt_comp_real hf hs).fderiv]
  rfl

/-! ### Charts under a rescaled label gradient -/

variable {S : Set E3} {B : E3 → E3} {s s₂ : E3 → ℝ}

theorem boozer_scale {X : ℝ × ℝ → E3} {v : ℝ × ℝ} {b c k : ℝ}
    (h : HasBoozerCoefficients B s X v b c)
    (hg : ∀ u : ℝ × ℝ, gradient s₂ (X u) = k • gradient s (X u)) :
    HasBoozerCoefficients B s₂ X v b (c / k) := by
  intro u
  obtain ⟨h1, h2⟩ := h u
  refine ⟨h1, ?_⟩
  show inner ℝ (gradient s₂ (X u)) (cross (B (X u)) (fderiv ℝ X u v)) /
      ‖gradient s₂ (X u)‖ ^ 2 = c / k
  rw [← h2, hg u, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  set n := ‖gradient s (X u)‖ ^ 2
  set m := inner ℝ (gradient s (X u)) (cross (B (X u)) (fderiv ℝ X u v))
  rcases eq_or_ne n 0 with hn | hn
  · simp [hn]
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  field_simp

theorem jointChart_scale {X : ℝ × ℝ → E3} {k : ℝ} (h : IsJointChart S B s X)
    (hg : ∀ y ∈ S, gradient s₂ y = k • gradient s y) : IsJointChart S B s₂ X where
  contDiff := h.contDiff
  range_eq := h.range_eq
  fibers := h.fibers
  immersion := h.immersion
  coefficients := by
    obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := h.coefficients
    have hg' : ∀ u : ℝ × ℝ, gradient s₂ (X u) = k • gradient s (X u) := fun u =>
      hg _ (h.range_eq ▸ Set.mem_range_self u)
    exact ⟨bθ, bφ, cθ / k, cφ / k, boozer_scale h1 hg', boozer_scale h2 hg'⟩

theorem rep_scale {X : ℝ × ℝ → E3} {M N : ℤ} {b : ℝ → ℝ} {k : ℝ}
    (h : IsPrimitiveRepresentation S B s X M N b)
    (hg : ∀ y ∈ S, gradient s₂ y = k • gradient s y) :
    IsPrimitiveRepresentation S B s₂ X M N b :=
  ⟨jointChart_scale h.1 hg, h.2⟩

/-! ### Levels of the relabeled label -/

variable {V : Set E3}

theorem leaf_relabel (h : IsRelabel I J f g f' g') (hsI : ∀ x ∈ V, s x ∈ I) {t : ℝ}
    (ht : t ∈ J) : leaf V (fun x => f (s x)) t = leaf V s (g t) := by
  ext x
  constructor
  · rintro ⟨hx, hxt⟩
    refine ⟨hx, ?_⟩
    rw [← hxt, h.left_inv _ (hsI x hx)]
  · rintro ⟨hx, hxt⟩
    exact ⟨hx, by show f (s x) = t; rw [hxt, h.right_inv t ht]⟩

/-- On a level `g t` the relabeled gradient is the constant `f' (g t)` times `∇s`. -/
theorem gradient_relabel_leaf (h : IsRelabel I J f g f' g')
    (hsd : ∀ x ∈ V, DifferentiableAt ℝ s x) {t : ℝ} (ht : t ∈ J) :
    ∀ y ∈ leaf V s (g t), gradient (fun x => f (s x)) y = f' (g t) • gradient s y := by
  rintro y ⟨hy, hyt⟩
  have := h.f_deriv (g t) (h.inv_mem t ht)
  rw [← hyt] at this ⊢
  exact gradient_comp_real this (hsd y hy)

theorem rep_relabel (h : IsRelabel I J f g f' g') (hsd : ∀ x ∈ V, DifferentiableAt ℝ s x)
    (hsI : ∀ x ∈ V, s x ∈ I) {t : ℝ} (ht : t ∈ J) {X : ℝ × ℝ → E3} {M N : ℤ} {b : ℝ → ℝ}
    (hX : IsPrimitiveRepresentation (leaf V s (g t)) B s X M N b) :
    IsPrimitiveRepresentation (leaf V (fun x => f (s x)) t) B (fun x => f (s x)) X M N b := by
  rw [leaf_relabel h hsI ht]
  exact rep_scale hX (gradient_relabel_leaf h hsd ht)

theorem rep_unrelabel (h : IsRelabel I J f g f' g') (hsd : ∀ x ∈ V, DifferentiableAt ℝ s x)
    (hsI : ∀ x ∈ V, s x ∈ I) {t : ℝ} (ht : t ∈ J) {X : ℝ × ℝ → E3} {M N : ℤ} {b : ℝ → ℝ}
    (hX : IsPrimitiveRepresentation (leaf V (fun x => f (s x)) t) B (fun x => f (s x)) X M N b) :
    IsPrimitiveRepresentation (leaf V s (g t)) B s X M N b := by
  rw [leaf_relabel h hsI ht] at hX
  refine rep_scale (k := (f' (g t))⁻¹) hX fun y hy => ?_
  rw [gradient_relabel_leaf h hsd ht y hy, smul_smul,
    inv_mul_cancel₀ (h.f'_ne (h.inv_mem t ht)), one_smul]

/-! ### The filling -/

theorem inside_relabel {U Γ : Set E3} (h : IsRelabel I J f g f' g')
    (hsI : ∀ x ∈ U \ Γ, s x ∈ I) {t : ℝ} (ht : t ∈ J) :
    inside U Γ (fun x => f (s x)) t = inside U Γ s (g t) := by
  ext x
  simp only [inside, Set.mem_union, Set.mem_ofPred_eq]
  refine or_congr Iff.rfl (and_congr_right fun hx => ?_)
  conv_lhs => rw [← h.right_inv t ht]
  exact h.mono.le_iff_le (hsI x hx) (h.inv_mem t ht)

/-- **Monotone relabeling of an angular filling.** -/
theorem filling_relabel {U Γ : Set E3} {p : E3 → ℝ} (hF : IsAngularFilling U Γ B p s I)
    (h : IsRelabel I J f g f' g') (hJo : IsOpen J) (hJc : J.OrdConnected) :
    IsAngularFilling U Γ B p (fun x => f (s x)) J := by
  have hL := hF.label
  have hsI : ∀ x ∈ U \ Γ, s x ∈ I := fun x hx => hL.image_eq ▸ Set.mem_image_of_mem s hx
  have hsd : ∀ x ∈ U \ Γ, DifferentiableAt ℝ s x := fun x hx =>
    (hL.smooth.contDiffAt (hL.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hgrad : ∀ x ∈ U \ Γ, gradient (fun y => f (s y)) x = f' (s x) • gradient s x :=
    fun x hx => gradient_comp_real (h.f_deriv _ (hsI x hx)) (hsd x hx)
  refine {
    solid := hF.solid
    equilibrium := hF.equilibrium
    axis := hF.axis
    label := {
      isOpen := hL.isOpen
      interval_open := hJo
      interval_connected := hJc
      interval_nonempty := by
        obtain ⟨t, ht⟩ := hL.interval_nonempty
        exact ⟨f t, h.maps_to t ht⟩
      image_eq := by
        ext t
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact h.maps_to _ (hsI x hx)
        · intro ht
          have : g t ∈ s '' (U \ Γ) := hL.image_eq ▸ h.inv_mem t ht
          obtain ⟨x, hx, hxt⟩ := this
          exact ⟨x, hx, by show f (s x) = t; rw [hxt, h.right_inv t ht]⟩
      smooth := h.f_smooth.comp hL.smooth hsI
      regular := fun x hx => by
        rw [hgrad x hx]
        exact smul_ne_zero (h.f'_ne (hsI x hx)) (hL.regular x hx)
      tangent := fun x hx => by
        rw [hgrad x hx, inner_smul_right, hL.tangent x hx, mul_zero]
      compact := fun t ht => by
        rw [leaf_relabel h hsI ht]
        exact hL.compact _ (h.inv_mem t ht)
      connected := fun t ht => by
        rw [leaf_relabel h hsI ht]
        exact hL.connected _ (h.inv_mem t ht)
      pressure := fun t ht => by
        rw [leaf_relabel h hsI ht]
        exact hL.pressure _ (h.inv_mem t ht) }
    enclosed := fun t ht => by
      rw [inside_relabel h hsI ht]
      exact hF.enclosed _ (h.inv_mem t ht)
    shrinking := fun W hW hΓ => by
      obtain ⟨t, ht, hsub⟩ := hF.shrinking W hW hΓ
      refine ⟨f t, h.maps_to t ht, ?_⟩
      rw [inside_relabel h hsI (h.maps_to t ht), h.left_inv t ht]
      exact hsub
    angular := fun t ht => by
      obtain ⟨X, M, N, b, hX⟩ := hF.angular _ (h.inv_mem t ht)
      exact ⟨X, M, N, b, rep_relabel h hsd hsI ht hX⟩ }

/-! ### The action data -/

variable {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a A₂ a₂ : ℝ → ℝ}

/-- **Monotone relabeling of regular action data.** The new profiles are `A ∘ g` and `(a ∘ g) g'`,
given pointwise on `J`. -/
theorem regularAction_relabel (hR : IsRegularAngularAction V B s I Φ K Ψ A a)
    (h : IsRelabel I J f g f' g') (hsd : ∀ x ∈ V, DifferentiableAt ℝ s x)
    (hsI : ∀ x ∈ V, s x ∈ I) (hA₂s : ContDiffOn ℝ ∞ A₂ J) (ha₂s : ContDiffOn ℝ ∞ a₂ J)
    (hA₂ : ∀ t ∈ J, A₂ t = A (g t)) (ha₂ : ∀ t ∈ J, a₂ t = a (g t) * g' t) :
    IsRegularAngularAction V B (fun x => f (s x)) J Φ K Ψ A₂ a₂ := by
  have hgrad : ∀ x ∈ V, gradient (fun y => f (s y)) x = f' (s x) • gradient s x :=
    fun x hx => gradient_comp_real (h.f_deriv _ (hsI x hx)) (hsd x hx)
  have hA₂' : ∀ x ∈ V, A₂ (f (s x)) = A (s x) := fun x hx => by
    rw [hA₂ _ (h.maps_to _ (hsI x hx)), h.left_inv _ (hsI x hx)]
  have ha₂' : ∀ x ∈ V, a₂ (f (s x)) * f' (s x) = a (s x) := fun x hx => by
    rw [ha₂ _ (h.maps_to _ (hsI x hx)), h.left_inv _ (hsI x hx), mul_assoc, mul_comm (g' _),
      h.deriv_mul _ (hsI x hx), mul_one]
  have horbit : ∀ t ∈ J, ∀ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf V (fun x => f (s x)) t) B (fun x => f (s x)) X M N b →
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ HasAngularOrbit Φ K X M N ε := fun t ht X M N b hX =>
    hR.orbit _ (h.inv_mem t ht) X M N b (rep_unrelabel h hsd hsI ht hX)
  exact {
    action := hR.action
    orbit := horbit
    orientation :=
      RotationExample.orientation_of_orbit hR.action.generator_smooth.continuousOn horbit
    label_invariant := fun x hx v => by
      show f (s (Φ v x)) = f (s x)
      rw [hR.label_invariant x hx v]
    strength_invariant := hR.strength_invariant
    field_invariant := hR.field_invariant
    volume_invariant := hR.volume_invariant
    tangent := fun x hx => by
      rw [fderiv_comp_real_apply (h.f_deriv _ (hsI x hx)) (hsd x hx), hR.tangent x hx, mul_zero]
    strength_deriv := hR.strength_deriv
    commute := hR.commute
    solenoidal := hR.solenoidal
    pairing_smooth := hA₂s
    speed_smooth := ha₂s
    no_common_zero := fun t ht => by
      rw [hA₂ t ht, ha₂ t ht]
      rcases hR.no_common_zero _ (h.inv_mem t ht) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (mul_ne_zero h1 (h.g'_ne ht))
    primitive := hR.primitive
    radial := by
      obtain ⟨ψ, hψ, hψd, hψe⟩ := hR.radial
      refine ⟨fun t => ψ (g t), hψ.comp h.g_smooth h.inv_mem, fun t ht => ?_, fun x hx => ?_⟩
      · rw [ha₂ t ht]
        exact (hψd _ (h.inv_mem t ht)).comp t (h.g_deriv t ht)
      · show Ψ x = ψ (g (f (s x)))
        rw [h.left_inv _ (hsI x hx), hψe x hx]
    pairing := fun x hx => by
      show angularPairing B K x = A₂ (f (s x))
      rw [hA₂' x hx, hR.pairing x hx]
    speed := fun x hx => by
      show gradient Ψ x = a₂ (f (s x)) • gradient (fun y => f (s y)) x
      rw [hgrad x hx, smul_smul, ha₂' x hx, hR.speed x hx]
    decomposition := fun x hx => by
      show strengthSq B x • K x =
        A₂ (f (s x)) • B x + a₂ (f (s x)) • cross (gradient (fun y => f (s y)) x) (B x)
      rw [hgrad x hx, cross_smul_left, smul_smul, ha₂' x hx, hA₂' x hx, hR.decomposition x hx] }

/-- **Monotone relabeling of extended action data.** -/
theorem extendedAction_relabel {U Γ : Set E3}
    (hE : IsExtendedAngularAction U Γ B s I Φ K Ψ A a)
    (h : IsRelabel I J f g f' g') (hsd : ∀ x ∈ U \ Γ, DifferentiableAt ℝ s x)
    (hsI : ∀ x ∈ U \ Γ, s x ∈ I) (hA₂s : ContDiffOn ℝ ∞ A₂ J) (ha₂s : ContDiffOn ℝ ∞ a₂ J)
    (hA₂ : ∀ t ∈ J, A₂ t = A (g t)) (ha₂ : ∀ t ∈ J, a₂ t = a (g t) * g' t) :
    IsExtendedAngularAction U Γ B (fun x => f (s x)) J Φ K Ψ A₂ a₂ where
  regular := regularAction_relabel hE.regular h hsd hsI hA₂s ha₂s hA₂ ha₂
  action := hE.action
  primitive := hE.primitive

end QS.CoreExample
