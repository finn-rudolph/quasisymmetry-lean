module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The mixed-arc system of `PeriodicMomentRigidity` in a commutative `ℝ`-algebra

The algebraic formulation lets the `MomentField*` modules use the system without importing
smooth functions. Names and statements are unchanged.

* `fS`, `fG`, `fT`: the moments `S`, `G`, `T` for a derivative `D`;
* `IsMixedArcSystem D …`: the moment equations with `w' = 2wx`, `m' = 2y/w` and `r = E - w/4`;
* `IsMixedArcSystem.map`: transport along a ring homomorphism commuting with `D`;
* `IsMixedArcSystem.exists_h`: introduce the scalar `h` in any field with a derivation.
-/

@[expose] public section

namespace QS.PeriodicMoment

section Formal

variable {A : Type*} [CommRing A] [Algebra ℝ A] [Inv A]

/-- The first moment `S = x y' - y x' + (E + r) y` for a derivative `D`. -/
noncomputable def fS (D : A → A) (E : ℝ) (x y : A) : A :=
  x * D y - y * D x + (algebraMap ℝ A E + (x ^ 2 + y ^ 2)) * y

/-- `G = g + w²/16 - (x' - 2y²)² - (y' + 2xy)² - λ S`. -/
noncomputable def fG (D : A → A) (E g lam : ℝ) (w x y : A) : A :=
  algebraMap ℝ A g + w ^ 2 * algebraMap ℝ A 16⁻¹ - (D x - 2 * y ^ 2) ^ 2 -
    (D y + 2 * x * y) ^ 2 - algebraMap ℝ A lam * fS D E x y

/-- The second moment `T = G/w - C y - m S'`. -/
noncomputable def fT (D : A → A) (E g lam Cc : ℝ) (w x y m : A) : A :=
  fG D E g lam w x y * w⁻¹ - algebraMap ℝ A Cc * y - m * D (fS D E x y)

/-- The mixed-arc system with `w' = 2wx`, `m' = 2y/w` and `r = E - w/4`, for a
derivative `D` on a commutative `ℝ`-algebra. -/
structure IsMixedArcSystem (D : A → A) (E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ) (w x y m : A) : Prop where
  w_deriv : D w = 2 * w * x
  m_deriv : D m = 2 * y * w⁻¹
  energy : x ^ 2 + y ^ 2 = algebraMap ℝ A E - w * algebraMap ℝ A 4⁻¹
  first : D (D (fS D E x y)) =
    w * (algebraMap ℝ A p₁ + 2 * algebraMap ℝ A p₂ * m +
      algebraMap ℝ A p₃ * (m ^ 2 + w⁻¹ ^ 2)) - algebraMap ℝ A α
  second : D (fT D E g lam Cc w x y m) =
    w * (algebraMap ℝ A p₀ + 2 * algebraMap ℝ A p₁ * m +
      algebraMap ℝ A p₂ * (m ^ 2 + w⁻¹ ^ 2)) - algebraMap ℝ A β

variable {B : Type*} [CommRing B] [Algebra ℝ B] [Inv B]

omit [Inv A] [Inv B] in
theorem map_fS (φ : A →+* B) {D : A → A} {D' : B → B} (hD : ∀ a, φ (D a) = D' (φ a))
    (hc : ∀ r : ℝ, φ (algebraMap ℝ A r) = algebraMap ℝ B r) (E : ℝ) (x y : A) :
    φ (fS D E x y) = fS D' E (φ x) (φ y) := by
  simp only [fS, map_add, map_sub, map_mul, map_pow, hD, hc]

theorem map_fT (φ : A →+* B) {D : A → A} {D' : B → B} (hD : ∀ a, φ (D a) = D' (φ a))
    (hc : ∀ r : ℝ, φ (algebraMap ℝ A r) = algebraMap ℝ B r) (E g lam Cc : ℝ) (w x y m : A)
    (hinv : φ w⁻¹ = (φ w)⁻¹) :
    φ (fT D E g lam Cc w x y m) = fT D' E g lam Cc (φ w) (φ x) (φ y) (φ m) := by
  simp only [fT, fG, map_add, map_sub, map_mul, map_pow, map_ofNat, hD, hc, hinv,
    map_fS φ hD hc]

/-- Transport of the system along a ring homomorphism commuting with the derivatives, the real
constants and the inverse of `w`. -/
theorem IsMixedArcSystem.map {D : A → A} {D' : B → B} {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ}
    {w x y m : A} (h : IsMixedArcSystem D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m) (φ : A →+* B)
    (hD : ∀ a, φ (D a) = D' (φ a)) (hc : ∀ r : ℝ, φ (algebraMap ℝ A r) = algebraMap ℝ B r)
    (hinv : φ w⁻¹ = (φ w)⁻¹) :
    IsMixedArcSystem D' E g lam Cc α β p₀ p₁ p₂ p₃ (φ w) (φ x) (φ y) (φ m) where
  w_deriv := by
    have := congrArg φ h.w_deriv
    simpa only [hD, map_mul, map_ofNat] using this
  m_deriv := by
    have := congrArg φ h.m_deriv
    simpa only [hD, map_mul, map_ofNat, hinv] using this
  energy := by
    have := congrArg φ h.energy
    simpa only [map_add, map_sub, map_mul, map_pow, hc] using this
  first := by
    have := congrArg φ h.first
    simpa only [hD, map_fS φ hD hc, map_add, map_sub, map_mul, map_pow, map_ofNat, hc, hinv]
      using this
  second := by
    have := congrArg φ h.second
    simpa only [hD, map_fT φ hD hc E g lam Cc w x y m hinv, map_add, map_sub, map_mul, map_pow,
      map_ofNat, hc, hinv] using this

/-- In any field with a derivation, if `r = x² + y² ≠ 0` there is
`h` with `x' = (2y - h)y - w/4`, `y' = (h - 2y)x`, and then `S = r h + w y/2`, `S' = r h'` and
`G = g - (h + λ)S`. Only `w' = 2wx` and the energy relation are used. -/
theorem IsMixedArcSystem.exists_h {K : Type*} [Field K] [hK : CharZero K] [Algebra ℝ K] {D : K → K}
    (hadd : ∀ a b, D (a + b) = D a + D b) (hmul : ∀ a b, D (a * b) = D a * b + a * D b)
    (hc : ∀ c : ℝ, D (algebraMap ℝ K c) = 0) {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m : K}
    (h : IsMixedArcSystem D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m) (hr : x ^ 2 + y ^ 2 ≠ 0) :
    ∃ hh : K, D x = (2 * y - hh) * y - w * algebraMap ℝ K 4⁻¹ ∧ D y = (hh - 2 * y) * x ∧
      fS D E x y = (x ^ 2 + y ^ 2) * hh + w * y * algebraMap ℝ K 2⁻¹ ∧
      D (fS D E x y) = (x ^ 2 + y ^ 2) * D hh ∧
      fG D E g lam w x y = algebraMap ℝ K g - (hh + algebraMap ℝ K lam) * fS D E x y := by
  have hsub : ∀ a b, D (a - b) = D a - D b := fun a b => by
    have := hadd (a - b) b
    rw [sub_add_cancel] at this
    rw [this]
    ring
  have hsq : ∀ a, D (a ^ 2) = 2 * a * D a := fun a => by
    rw [sq, hmul]
    ring
  have c4 : algebraMap ℝ K 4⁻¹ = (4 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  have c2 : algebraMap ℝ K 2⁻¹ = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  have c16 : algebraMap ℝ K 16⁻¹ = (16 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  -- derivative of the energy relation
  have hE : x * (D x + w / 4) + y * D y = 0 := by
    have h1 := congrArg D h.energy
    rw [hadd, hsq, hsq, hsub, hc, hmul, hc, h.w_deriv, c4] at h1
    linear_combination h1 / 2
  obtain ⟨hh, hh_def⟩ : ∃ hh : K, hh = 2 * y + (x * D y - y * (D x + w / 4)) / (x ^ 2 + y ^ 2) :=
    ⟨_, rfl⟩
  have hx' : D x = (2 * y - hh) * y - w / 4 := by
    rw [hh_def]
    field_simp
    linear_combination (4 * x) * hE
  have hy' : D y = (hh - 2 * y) * x := by
    rw [hh_def]
    field_simp
    linear_combination (4 * y) * hE
  have hS : fS D E x y = (x ^ 2 + y ^ 2) * hh + w * y / 2 := by
    have hen := h.energy
    rw [c4] at hen
    simp only [fS]
    rw [hx', hy']
    linear_combination (-y) * hen
  refine ⟨hh, by rw [hx', c4]; ring, hy', by rw [hS, c2]; ring, ?_, ?_⟩
  · rw [hS]
    have hr' : D (x ^ 2 + y ^ 2) = -(w * x) / 2 := by
      rw [hadd, hsq, hsq, hx', hy']
      ring
    have h2 : D (w * y / 2) = (D w * y + w * D y) / 2 := by
      rw [div_eq_mul_inv, hmul, hmul, ← c2, hc, c2]
      ring
    rw [hadd, hmul, hr', h2, h.w_deriv, hy']
    ring
  · simp only [fG]
    rw [c16, hS, hx', hy']
    ring

end Formal

end QS.PeriodicMoment
