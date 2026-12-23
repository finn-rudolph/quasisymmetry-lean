module

public import QS.Proofs.MomentFieldState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The mixed arc with unit drift

The system of `BinormalSliceRigidity` uses the moments and forcing terms of
`PeriodicMomentRigidity` (`MomentFieldSystem` and `MomentFieldState`).
The two unit-drift terms cancel in `eq4`. In its derivative the correction is
`-r R_m` since `m' = 1 + 2y/w`. The constants α and β can be arbitrary for this argument.
-/

@[expose] public section

namespace QS.SliceDrift

open QS.PeriodicMoment

section Formal

variable {A : Type*} [CommRing A] [Algebra ℝ A] [Inv A]

/-- The drifting moment equations with `w' = 2wx`, `m' = 1 + 2y/w` and `r = E - w/4`, for a
derivative `D` on a commutative `ℝ`-algebra. -/
structure DriftArc (D : A → A) (E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ) (w x y m : A) : Prop where
  w_deriv : D w = 2 * w * x
  m_deriv : D m = 1 + 2 * y * w⁻¹
  energy : x ^ 2 + y ^ 2 = algebraMap ℝ A E - w * algebraMap ℝ A 4⁻¹
  first : D (D (fS D E x y)) =
    w * (algebraMap ℝ A p₁ + 2 * algebraMap ℝ A p₂ * m +
      algebraMap ℝ A p₃ * (m ^ 2 + w⁻¹ ^ 2)) - algebraMap ℝ A α
  second : D (fT D E g lam Cc w x y m) =
    w * (algebraMap ℝ A p₀ + 2 * algebraMap ℝ A p₁ * m +
      algebraMap ℝ A p₂ * (m ^ 2 + w⁻¹ ^ 2)) - algebraMap ℝ A β - D (fS D E x y)

variable {B : Type*} [CommRing B] [Algebra ℝ B] [Inv B]

/-- Transport of the system along a ring homomorphism commuting with the derivatives, the real
constants and the inverse of `w`. -/
theorem DriftArc.map {D : A → A} {D' : B → B} {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ}
    {w x y m : A} (h : DriftArc D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m) (φ : A →+* B)
    (hD : ∀ a, φ (D a) = D' (φ a)) (hc : ∀ r : ℝ, φ (algebraMap ℝ A r) = algebraMap ℝ B r)
    (hinv : φ w⁻¹ = (φ w)⁻¹) :
    DriftArc D' E g lam Cc α β p₀ p₁ p₂ p₃ (φ w) (φ x) (φ y) (φ m) where
  w_deriv := by
    have := congrArg φ h.w_deriv
    simpa only [hD, map_mul, map_ofNat] using this
  m_deriv := by
    have := congrArg φ h.m_deriv
    simpa only [hD, map_add, map_one, map_mul, map_ofNat, hinv] using this
  energy := by
    have := congrArg φ h.energy
    simpa only [map_add, map_sub, map_mul, map_pow, hc] using this
  first := by
    have := congrArg φ h.first
    simpa only [hD, map_fS φ hD hc, map_add, map_sub, map_mul, map_pow, map_ofNat, hc, hinv]
      using this
  second := by
    have := congrArg φ h.second
    simpa only [hD, map_fT φ hD hc E g lam Cc w x y m hinv, map_fS φ hD hc, map_add, map_sub, map_mul, map_pow,
      map_ofNat, hc, hinv] using this

/-- In any field with a derivation, if `r = x² + y² ≠ 0` there is
`h` with `x' = (2y - h)y - w/4`, `y' = (h - 2y)x`, and then `S = r h + w y/2`, `S' = r h'` and
`G = g - (h + λ)S`. Only `w' = 2wx` and the energy relation are used. -/
theorem DriftArc.exists_h {K : Type*} [Field K] [hK : CharZero K] [Algebra ℝ K] {D : K → K}
    (hadd : ∀ a b, D (a + b) = D a + D b) (hmul : ∀ a b, D (a * b) = D a * b + a * D b)
    (hc : ∀ c : ℝ, D (algebraMap ℝ K c) = 0) {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m : K}
    (h : DriftArc D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m) (hr : x ^ 2 + y ^ 2 ≠ 0) :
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

open QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- The mixed-arc system in a field with a derivation, with the scalar `h`: the output of
`DriftArc.exists_h`. -/
structure DriftState (D : K → K) (E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ) (w x y m h : K) : Prop where
  deriv : IsRealDeriv D
  sys : DriftArc D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m
  w_ne : w ≠ 0
  x_deriv : D x = (2 * y - h) * y - w * algebraMap ℝ K 4⁻¹
  y_deriv : D y = (h - 2 * y) * x
  S_eq : fS D E x y = (x ^ 2 + y ^ 2) * h + w * y * algebraMap ℝ K 2⁻¹
  dS_eq : D (fS D E x y) = (x ^ 2 + y ^ 2) * D h
  G_eq : fG D E g lam w x y = algebraMap ℝ K g - (h + algebraMap ℝ K lam) * fS D E x y

/-- The scalar `h` exists as soon as `r = x² + y² ≠ 0`. -/
theorem DriftArc.exists_state [CharZero K] {D : K → K} (hD : IsRealDeriv D)
    {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m : K}
    (h : DriftArc D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m) (hw : w ≠ 0)
    (hr : x ^ 2 + y ^ 2 ≠ 0) :
    ∃ hh : K, DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m hh := by
  obtain ⟨hh, h1, h2, h3, h4, h5⟩ := h.exists_h hD.add hD.mul hD.const hr
  exact ⟨hh, hD, h, hw, h1, h2, h3, h4, h5⟩

variable {D : K → K} {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m h : K}

/-- `D_* h' = L`, from the second row. -/
theorem DriftState.eq4 [CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) :
    dStar (algebraMap ℝ K E) (algebraMap ℝ K lam) x y h * D h =
      lForce (algebraMap ℝ K g) (algebraMap ℝ K lam) (algebraMap ℝ K Cc) (algebraMap ℝ K α)
        (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂)
        (algebraMap ℝ K p₃) w x y m h := by
  have hD := hs.deriv
  have hν : w * w⁻¹ = 1 := mul_inv_cancel₀ hs.w_ne
  have hDinv : D w⁻¹ = -(2 * w * x) * w⁻¹ ^ 2 := by rw [hD.inv hs.w_ne, hs.sys.w_deriv]
  have hG' : D (fG D E g lam w x y) = -(D h) * ((x ^ 2 + y ^ 2) * h + w * y * algebraMap ℝ K 2⁻¹) -
      (h + algebraMap ℝ K lam) * ((x ^ 2 + y ^ 2) * D h) := by
    rw [hs.G_eq, hD.sub, hD.const, hD.mul, hD.add, hD.const, hs.dS_eq, hs.S_eq]
    ring
  have hT : D (fT D E g lam Cc w x y m) = D (fG D E g lam w x y) * w⁻¹ +
      fG D E g lam w x y * D w⁻¹ - algebraMap ℝ K Cc * D y -
      (D m * D (fS D E x y) + m * D (D (fS D E x y))) := by
    simp only [fT, hD.sub, hD.mul, hD.const]
    ring
  have h2 := hs.sys.second
  rw [hT, hs.sys.first, hG', hs.dS_eq, hs.G_eq, hs.S_eq, hs.sys.m_deriv, hs.y_deriv, hDinv] at h2
  have hen := hs.sys.energy
  simp only [map_inv₀, map_ofNat] at h2 hen
  simp only [dStar, lForce, aOne, aZero, rForce]
  set cE := algebraMap ℝ K E
  set cg := algebraMap ℝ K g
  set cl := algebraMap ℝ K lam
  set cC := algebraMap ℝ K Cc
  set ca := algebraMap ℝ K α
  set cb := algebraMap ℝ K β
  set c0 := algebraMap ℝ K p₀
  set c1 := algebraMap ℝ K p₁
  set c2 := algebraMap ℝ K p₂
  set c3 := algebraMap ℝ K p₃
  linear_combination (-w / 2) * h2 + (
      -cg*w⁻¹*w*x - cg*x + h^2*w⁻¹*w*x^3 + h^2*w⁻¹*w*x*y^2 + h^2*x^3 + h^2*x*y^2 +
      h*cl*w⁻¹*w*x^3 + h*cl*w⁻¹*w*x*y^2 + h*cl*x^3 + h*cl*x*y^2 + h*w⁻¹*w^2*x*y/2 - h*(D h)*x^2
      - h*(D h)*y^2 + h*w*x*y/2 + cl*w⁻¹*w^2*x*y/2 - cl*(D h)*x^2/2 - cl*(D h)*y^2/2 +
      cl*w*x*y/2 - m*w⁻¹*c3*w/2 - m*c3/2 - w⁻¹*c2*w/2 - c2/2 - (D h)*w*y/4 - (D h)*x^2*y - (D
      h)*y^3) * hν + (
      -(D h)*y) * hen

/-- The derivative of `eq4` cleared with the first row: `r² h'² + r² y h³ = Ψ - r R_m`. -/
theorem DriftState.eqStar [CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) :
    (x ^ 2 + y ^ 2) ^ 2 * D h ^ 2 + (x ^ 2 + y ^ 2) ^ 2 * y * h ^ 3 =
      psi (algebraMap ℝ K E) (algebraMap ℝ K g) (algebraMap ℝ K lam) (algebraMap ℝ K Cc)
        (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
        (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w x y m h (D h) -
        (x ^ 2 + y ^ 2) * rForceM (algebraMap ℝ K α) (algebraMap ℝ K p₁)
          (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m := by
  have hD := hs.deriv
  have De4 := congrArg D hs.eq4
  have e1 : D ((x ^ 2 + y ^ 2) * D h) = phiForce (algebraMap ℝ K α) (algebraMap ℝ K p₁)
      (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m := by
    rw [← hs.dS_eq]
    exact hs.sys.first
  simp only [dStar, lForce, aOne, aZero, rForce, hD.add, hD.sub, hD.mul, hD.sq, hD.cube,
    hD.div_ofNat, hD.const, hD.ofNat] at De4
  rw [hs.x_deriv, hs.y_deriv, hs.sys.w_deriv, hs.sys.m_deriv] at De4
  simp only [hD.add, hD.mul, hD.sq] at e1
  rw [hs.x_deriv, hs.y_deriv] at e1
  simp only [map_inv₀, map_ofNat] at De4 e1
  simp only [psi, psiQ2, psiQ1, psiQ0, psiS1, psiS0, rForceW, rForceM, dStar, phiForce] at e1 ⊢
  linear_combination (x ^ 2 + y ^ 2) * De4 -
    ((x ^ 2 + y ^ 2) * h + algebraMap ℝ K E * y + algebraMap ℝ K lam * (x ^ 2 + y ^ 2) / 2) * e1

end QS.SliceDrift
