module

public import QS.Defs.AngularAction
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The reversal clause of `RegularAngularAction` (`statements/RegularAngularAction.md`).

`IsRegularAngularAction.reverse` derives the reversed predicate from the predicate itself,
field by field: every sign `ε` becomes `-ε`, the primitive `ψ` becomes `C - ψ`. -/

public section

namespace QS.RegularAction

open scoped ContDiff

theorem sameAngle_neg_zero_iff {v : ℝ} : SameAngle (-v) 0 ↔ SameAngle v 0 := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; linarith⟩

theorem cross_neg_right (a b : E3) : cross a (-b) = -cross a b := by
  have h := cross_smul_right (-1 : ℝ) a b
  rwa [neg_one_smul, neg_one_smul] at h

theorem gradient_const_sub (C : ℝ) (Ψ : E3 → ℝ) (x : E3) :
    gradient (fun y => C - Ψ y) x = -gradient Ψ x := by
  simp only [gradient, fderiv_const_sub, map_neg]

theorem divergence_neg (K : E3 → E3) (x : E3) : divergence (-K) x = -divergence K x := by
  simp only [divergence, partialDeriv, fderiv_neg, neg_apply, PiLp.neg_apply,
    Finset.sum_neg_distrib]

theorem lieBracket_neg_left (K B : E3 → E3) (x : E3) :
    VectorField.lieBracket ℝ (-K) B x = -VectorField.lieBracket ℝ K B x := by
  simp only [VectorField.lieBracket, fderiv_neg, Pi.neg_apply, map_neg, neg_apply]
  abel

/-- The angular description with the opposite sign for the reversed action. -/
theorem hasAngularOrbit_reverse {Φ : ℝ → E3 → E3} {K : E3 → E3} {X : ℝ × ℝ → E3} {M N : ℤ}
    {ε : ℝ} (h : HasAngularOrbit Φ K X M N ε) :
    HasAngularOrbit (fun v => Φ (-v)) (-K) X M N (-ε) := by
  intro u
  obtain ⟨h1, h2⟩ := h u
  refine ⟨?_, fun v => ?_⟩
  · simp only [Pi.neg_apply, h1, neg_smul, map_neg]
  · simp only [h2 (-v), neg_smul, smul_neg]

theorem sign_neg {ε : ℝ} (h : ε = 1 ∨ ε = -1) : -ε = 1 ∨ -ε = -1 := by
  rcases h with rfl | rfl
  · right; rfl
  · left; norm_num

/-- The free action in reversed time. -/
theorem IsFreeCircleAction.reverse {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3}
    (h : IsFreeCircleAction V Φ K) : IsFreeCircleAction V (fun v => Φ (-v)) (-K) where
  smooth := by
    have hm : Set.MapsTo (fun p : ℝ × E3 => (-p.1, p.2)) (Set.univ ×ˢ V) (Set.univ ×ˢ V) :=
      fun p hp => ⟨trivial, hp.2⟩
    have hc : ContDiff ℝ ∞ (fun p : ℝ × E3 => (-p.1, p.2)) := by fun_prop
    exact h.smooth.comp hc.contDiffOn hm
  generator_smooth := h.generator_smooth.neg
  nonzero x hx := by simpa using h.nonzero x hx
  image_eq v := h.image_eq (-v)
  zero x hx := by simpa using h.zero x hx
  add x hx v w := by
    simp only [neg_add]
    exact h.add x hx (-v) (-w)
  free x hx v := by
    rw [← sameAngle_neg_zero_iff]
    exact h.free x hx (-v)
  velocity x hx v := by
    have h1 := h.velocity x hx (-v)
    have h2 : HasDerivAt (fun w : ℝ => -w) (-1) v := hasDerivAt_neg' v
    have := h1.scomp v h2
    simpa [Function.comp_def] using this

/-- **The reversal clause of `RegularAngularAction`.** Reversing the orientation of a regular
angular action gives another one, with data `(Φ_{-v}, -K, C - Ψ, -A, -a)` for every constant
`C`. -/
theorem IsRegularAngularAction.reverse {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (h : IsRegularAngularAction V B s I Φ K Ψ A a) (C : ℝ) :
    IsRegularAngularAction V B s I (fun v => Φ (-v)) (-K) (fun x => C - Ψ x) (-A) (-a) where
  action := IsFreeCircleAction.reverse h.action
  orbit t ht X M N b hX := by
    obtain ⟨ε, hε, hO⟩ := h.orbit t ht X M N b hX
    exact ⟨-ε, sign_neg hε, hasAngularOrbit_reverse hO⟩
  orientation D hD X hX M N hph := by
    obtain ⟨ε, hε, hO⟩ := h.orientation D hD X hX M N hph
    exact ⟨-ε, sign_neg hε, fun t ht => hasAngularOrbit_reverse (hO t ht)⟩
  label_invariant x hx v := h.label_invariant x hx (-v)
  strength_invariant x hx v := h.strength_invariant x hx (-v)
  field_invariant x hx v := h.field_invariant x hx (-v)
  volume_invariant x hx v := h.volume_invariant x hx (-v)
  tangent x hx := by simp [h.tangent x hx]
  strength_deriv x hx := by simp [h.strength_deriv x hx]
  commute x hx := by rw [lieBracket_neg_left, h.commute x hx, neg_zero]
  solenoidal x hx := by rw [divergence_neg, h.solenoidal x hx, neg_zero]
  pairing_smooth := h.pairing_smooth.neg
  speed_smooth := h.speed_smooth.neg
  no_common_zero t ht := by
    rcases h.no_common_zero t ht with h1 | h1
    · left; simpa using h1
    · right; simpa using h1
  primitive :=
    { smooth := contDiffOn_const.sub h.primitive.smooth
      gradient_eq := fun x hx => by
        rw [gradient_const_sub, h.primitive.gradient_eq x hx, Pi.neg_apply, cross_neg_right] }
  radial := by
    obtain ⟨ψ, hψ, hd, hΨ⟩ := h.radial
    refine ⟨fun t => C - ψ t, contDiffOn_const.sub hψ, fun t ht => ?_, fun x hx => ?_⟩
    · exact (hd t ht).const_sub C
    · simp only [hΨ x hx]
  pairing x hx := by
    have := h.pairing x hx
    simp only [angularPairing, Pi.neg_apply, inner_neg_right] at this ⊢
    rw [this]
  speed x hx := by
    rw [gradient_const_sub, h.speed x hx, Pi.neg_apply, neg_smul]
  decomposition x hx := by
    simp only [Pi.neg_apply, smul_neg, neg_smul]
    rw [h.decomposition x hx, neg_add]

end QS.RegularAction
