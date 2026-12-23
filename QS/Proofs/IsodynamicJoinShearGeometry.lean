module

public import QS.Defs.FamilyTranslation
public import QS.Proofs.IsodynamicJoinShearAlgebra
import QS.Proofs.IsodynamicJoinShearTransfer
import QS.Proofs.IsodynamicJoinGeometry
import QS.Proofs.IsodynamicJoinShearClosure
import QS.Proofs.IsodynamicJoinShearProfile

/-! Geometry for `QS.IsodynamicJoinShear`.

The data of `QS.IsodynamicJoinGeometry` include the coefficient `w` of `B × Z = w ∇s`, the force
coefficient `P`, the pairing `A`, the strength `F₀`, the first integral `K`, and the roots
`x₀ < 0 < a < b` of the cubic `c`, with `x(S₀) = [a, b]`.

* `meridian_closure` expresses closure in the variable `t` using
  `QS.IsodynamicJoin.meridian_curve` and the one-variable result `closureIntegral_of_curve` in
  `IsodynamicJoinShearClosure`.
* `profile_row_middle` uses `profile_rows_geom` in `IsodynamicJoinShearProfile` with the jet
  calculations in `IsodynamicJoinShearFlux` and `IsodynamicJoinShearKappa`.
* `shear_transfer` identifies `c₁c₂' - c₂c₁'` at `t₀` as a nonzero multiple of `shearIntegral`
  and gives first jets `Φ₁ K₁ P₁ A₁` satisfying `ProfileRows`. -/

public section

namespace QS.JoinShear

/-- **Closure of the meridian**: `I = ∫_a^b (K - P x/2) dx/√c = 0`,
written in the variable `t` of `x = (a+b)/2 + (b-a)/2 cos t` (`dx/√c = -2 dt/(|P| √(x - x₀))`).
Flux jets of order one suffice. -/
theorem meridian_closure (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 1)
    (w P A F₀ K x₀ a b : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0) (hF₀ : 0 < F₀)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (hx₀ : x₀ < 0) (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b) :
    closureIntegral K P x₀ a b = 0 := by
  obtain ⟨xf, qf, zf, hxf, hqf, hzf, hE, -, hzb, hrange⟩ :=
    QS.IsodynamicJoin.meridian_curve hset hknown hjet w P A F₀ K hw hF₀
      (fun y hy => (hS y hy).2.1) (fun y hy => (hS y hy).2.2.1) (fun y hy => (hS y hy).2.2.2.1)
      (fun y hy => (hS y hy).2.2.2.2.1) (fun y hy => (hS y hy).2.2.2.2.2.1)
      (fun y hy => (hS y hy).2.2.2.2.2.2)
  have hxab : ∀ t, a ≤ xf t ∧ xf t ≤ b := by
    intro t
    have hmem : (xf t, zf t) ∈
        (fun y => (‖rotationField o e y‖ ^ 2, inner ℝ (y - o) e)) '' leaf V s t₀ := by
      rw [hrange]; exact ⟨t, rfl⟩
    obtain ⟨y, hy, hyt⟩ := hmem
    have hx : ‖rotationField o e y‖ ^ 2 ∈ Set.Icc a b := by rw [← himg]; exact ⟨y, hy, rfl⟩
    rw [show ‖rotationField o e y‖ ^ 2 = xf t from congrArg Prod.fst hyt] at hx
    exact hx
  exact closureIntegral_of_curve hP hx₀ ha hab hroots hxf hqf hzf hE hxab hzb

/-- The first jet `Φ₁ = dF/dΨ` of the strength at the join: `∂_t F(X_t u) = w Φ₁` at `t₀`
(independent of `u` by `HasFluxStrengthJet`). -/
noncomputable def strengthJet (B : E3 → E3) (X : ℝ → ℝ × ℝ → E3) (t₀ w : ℝ) : ℝ :=
  deriv (fun t => strengthSq B (X t 0)) t₀ / w

/-- The first jet `A₁ = dA/dΨ` of the pairing at the join: `∂_t ⟨B, Z⟩(X_t u) = w A₁` at `t₀`. -/
noncomputable def pairingJet (B Z : E3 → E3) (X : ℝ → ℝ × ℝ → E3) (t₀ w : ℝ) : ℝ :=
  deriv (fun t => angularPairing B Z (X t 0)) t₀ / w

/-- `P₁` solved from the row `q₂ = 0` of `ProfileRows`. -/
noncomputable def forceJet (F₀ Φ₁ P : ℝ) : ℝ := (3 / 2 * P ^ 2 + 1 / 2 * Φ₁ * P) / F₀

/-- `K₁` solved from the row `q₀ = 0` of `ProfileRows`. -/
noncomputable def integralJet (F₀ K A A₁ : ℝ) : ℝ := (2 * K ^ 2 - 2 * F₀ + 2 * A * A₁ * K) / (2 * A ^ 2)

/-- The middle profile equation `q₁ = 0`. With `P₁` and `K₁` solved
from `q₂ = 0` and `q₀ = 0` (geometrically `P₁ = p''(0) + Φ₂/2` and `K₁ = Xκ` on `S₀`), this is
the remaining content of `ProfileRows`. It is the only place where flux jets of order two enter. -/
theorem profile_row_middle (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 2)
    (w P A F₀ K x₀ a b : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0) (hF₀ : 0 < F₀)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (hx₀ : x₀ < 0) (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b) :
    let Φ₁ := strengthJet B X t₀ w
    let A₁ := pairingJet B Z X t₀ w
    2 * integralJet F₀ K A A₁ * F₀ - 4 * K * P + forceJet F₀ Φ₁ P * A ^ 2 - Φ₁ * K -
      A * A₁ * P = 0 := by
  obtain ⟨K₁, P₁, h2, h1, h0⟩ := profile_rows_geom V B p s I X M N Φ Z o e t₀ hset hknown hjet
    w P A F₀ K a b hw hP hA hF₀ hS hab himg
  set Φ₁ := deriv (fun t => strengthSq B (X t 0)) t₀ / w with hΦ₁
  set A₁ := deriv (fun t => angularPairing B Z (X t 0)) t₀ / w with hA₁
  have hP₁ : forceJet F₀ Φ₁ P = P₁ := by
    unfold forceJet; rw [div_eq_iff hF₀.ne']; linarith
  have hK₁ : integralJet F₀ K A A₁ = K₁ := by
    have hA2 : 2 * A ^ 2 ≠ 0 := by positivity
    unfold integralJet; rw [div_eq_iff hA2]; linarith
  show 2 * integralJet F₀ K A A₁ * F₀ - 4 * K * P + forceJet F₀ Φ₁ P * A ^ 2 - Φ₁ * K -
    A * A₁ * P = 0
  rw [hP₁, hK₁]
  linear_combination h1

/-- The profile equations at the join: `q₂ = 0` and `q₀ = 0` by the choice of `P₁, K₁`,
`q₁ = 0` by `profile_row_middle`. -/
theorem profile_rows (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 2)
    (w P A F₀ K x₀ a b : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0) (hF₀ : 0 < F₀)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (hx₀ : x₀ < 0) (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b) :
    let Φ₁ := strengthJet B X t₀ w
    let A₁ := pairingJet B Z X t₀ w
    ProfileRows F₀ Φ₁ K P A (integralJet F₀ K A A₁) (forceJet F₀ Φ₁ P) A₁ := by
  intro Φ₁ A₁
  have hmid := profile_row_middle V B p s I X M N Φ Z o e t₀ hset hknown hjet w P A F₀ K x₀ a b
    hw hP hA hF₀ hS hx₀ ha hab hroots himg
  refine ⟨?_, by linear_combination hmid, ?_⟩
  · unfold forceJet; field_simp; ring
  · unfold integralJet; field_simp; ring

/-- The shear at `t₀` is a nonzero multiple of `shearIntegral` with the first jets `Φ₁, A₁` of
strength and pairing. The multiplier is `κ = ς w³/(π |P|)` for the orientation sign `ς` in
`shear_formula_of`. Flux jets of order one suffice. -/
theorem shear_formula (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 2)
    (w P A F₀ K x₀ a b : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0) (hF₀ : 0 < F₀)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (hx₀ : x₀ < 0) (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b) :
    let c := fun (v : ℝ × ℝ) (t : ℝ) =>
      let y := X t 0
      inner ℝ (gradient s y) (cross (B y) (fderiv ℝ (X t) 0 v)) / ‖gradient s y‖ ^ 2
    let c₁ := c (1, 0)
    let c₂ := c (0, 1)
    ∃ κ : ℝ, κ ≠ 0 ∧ c₁ t₀ * deriv c₂ t₀ - c₂ t₀ * deriv c₁ t₀ =
      κ * shearIntegral F₀ (strengthJet B X t₀ w) K P A (pairingJet B Z X t₀ w) x₀ a b :=
  -- The transfer and its two geometric lemmas, `IsodynamicJoinShearTransfer.lean`
  shear_formula_of V B p s I X M N Φ Z o e t₀ hset hknown (fun j hj u u' => hjet j (by omega) u u')
    w P A F₀ K x₀ a b hw hP hA hF₀ hS hx₀ ha hab hroots himg

/-- **The transfer.** Under the shear hypotheses, with the data of `IsodynamicJoinGeometry`, there
are first jets `Φ₁ K₁ P₁ A₁` (of `|B|²`, of the first integral, of the force coefficient and
of the pairing, in the flux variable `Ψ`) satisfying `ProfileRows`, and a nonzero `κ`, with
`c₁c₂' - c₂c₁' = κ · shearIntegral` at `t₀`. -/
theorem shear_transfer (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ)
    (hset : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hknown : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 2)
    (w P A F₀ K x₀ a b : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0) (hF₀ : 0 < F₀)
    (hS : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ∧
      cross (B y) (Z y) = w • gradient s y ∧
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) ∧
      angularPairing B Z y = A ∧ strengthSq B y = F₀ ∧
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (cross (B y) (Z y)) e ^ 2 =
        ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (hx₀ : x₀ < 0) (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (himg : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b) :
    let c := fun (v : ℝ × ℝ) (t : ℝ) =>
      let y := X t 0
      inner ℝ (gradient s y) (cross (B y) (fderiv ℝ (X t) 0 v)) / ‖gradient s y‖ ^ 2
    let c₁ := c (1, 0)
    let c₂ := c (0, 1)
    ∃ Φ₁ K₁ P₁ A₁ κ : ℝ, κ ≠ 0 ∧ ProfileRows F₀ Φ₁ K P A K₁ P₁ A₁ ∧
      c₁ t₀ * deriv c₂ t₀ - c₂ t₀ * deriv c₁ t₀ =
        κ * shearIntegral F₀ Φ₁ K P A A₁ x₀ a b := by
  obtain ⟨κ, hκ, heq⟩ := shear_formula V B p s I X M N Φ Z o e t₀ hset hknown hjet w P A F₀ K x₀ a b
    hw hP hA hF₀ hS hx₀ ha hab hroots himg
  exact ⟨_, _, _, _, κ, hκ, profile_rows V B p s I X M N Φ Z o e t₀ hset hknown hjet w P A F₀ K
    x₀ a b hw hP hA hF₀ hS hx₀ ha hab hroots himg, heq⟩

end QS.JoinShear
