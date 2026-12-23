module

public import QS.Defs.ActionAverage
public import QS.Defs.FamilyTranslation

/-! The normalized data and product chart at a flat isodynamic surface.
See `statements/FlatFrontierEstimates.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

/-- The fields, profiles and coordinates of a rotational collar.
The conditions on these data are in `FlatCollar.Valid`. -/
structure FlatCollar where
  V : Set E3
  B : E3 → E3
  p : E3 → ℝ
  s : E3 → ℝ
  I : Set ℝ
  X : ℝ → ℝ × ℝ → E3
  M : ℤ
  N : ℤ
  Φ : ℝ → E3 → E3
  Z : E3 → E3
  o : E3
  e : E3
  t₀ : ℝ
  w : ℝ → ℝ
  Ψ : E3 → ℝ
  A : ℝ → ℝ
  l : E3 → ℝ
  W : Set E3
  χ : ℝ × ℝ × ℝ → E3
  L : ℝ
  ε : ℝ
  F : ℝ → ℝ

namespace FlatCollar

noncomputable section

/-- Reference flux, averaged over the spatial rotation. -/
def mean (d : FlatCollar) := actionMean (rotatePoint d.o d.e) d.Ψ

/-- Reference field, with the pairing profile expressed in flux. -/
def star (d : FlatCollar) (y : E3) : E3 :=
  let R := rotationField d.o d.e y
  (‖R‖ ^ 2)⁻¹ • (cross R (gradient d.mean y) + d.A (d.mean y) • R)

/-- Actual departure of the two generators. -/
def departure (d : FlatCollar) := d.Z - rotationField d.o d.e

/-- The source h_a for positive speed w. -/
def source (d : FlatCollar) (y : E3) := -d.l y / d.w (d.s y)

/-- One-sided coordinate strip with unrestricted lifted angles. -/
def strip (τ : ℝ) : Set (ℝ × ℝ × ℝ) := Set.Icc 0 τ ×ˢ Set.univ

/-- The physical reference slab. -/
def slab (d : FlatCollar) (τ : ℝ) : Set E3 := d.χ '' strip τ

/-- Coordinates on the full two-sided collar. -/
def box (d : FlatCollar) : Set (ℝ × ℝ × ℝ) := Set.Icc (-d.ε) d.ε ×ˢ Set.univ

/-- Mean of the departure in the rotating frame. -/
def rotatingMean (d : FlatCollar) (x : E3) : E3 :=
  (2 * Real.pi)⁻¹ • ∫ v in (0 : ℝ)..2 * Real.pi,
    rotateVector d.e (-v) (d.departure (rotatePoint d.o d.e v x))

end

/-- Rotation is known on the lower side. The speed is positive, flux vanishes on the
joining surface and the chart is smooth up to both ends. Flux jets are specified separately. -/
structure Valid (d : FlatCollar) : Prop where
  frontier : FrontierSetting d.V d.B d.p d.s d.I d.X d.M d.N d.Φ d.Z d.o d.e d.t₀
  below : MatchesRotationOn d.V d.s (d.I ∩ Set.Iio d.t₀) d.Z d.o d.e
  speed : ContDiffOn ℝ ∞ d.w d.I
  positive : ∀ t ∈ d.I, 0 < d.w t
  primitive : IsActionPrimitive d.V d.B d.Z d.Ψ
  radial : HasRadialPrimitive d.V d.s d.I d.Ψ d.w
  centered : ∀ x ∈ leaf d.V d.s d.t₀, d.Ψ x = 0
  profile : ContDiffOn ℝ ∞ d.A (d.Ψ '' d.V)
  pairing : ∀ x ∈ d.V, angularPairing d.B d.Z x = d.A (d.Ψ x)
  smooth_l : ContDiffOn ℝ ∞ d.l d.V
  form : ∀ x ∈ d.V, ∀ ξ : E3,
    lieMagneticForm d.B d.Z x ξ = d.l x * inner ℝ (gradient d.s x) ξ
  op : IsOpen d.W
  sub : d.W ⊆ d.V
  stable : ∀ y ∈ d.W, ∀ φ : ℝ, rotatePoint d.o d.e φ y ∈ d.W
  off_axis : ∀ y ∈ d.W, rotationField d.o d.e y ≠ 0
  width : 0 < d.ε
  length : 0 < d.L
  chart : ∀ u ∈ d.box, ContDiffAt ℝ ∞ d.χ u ∧ Function.Bijective (fderiv ℝ d.χ u) ∧
    d.χ u ∈ d.W ∧ d.mean (d.χ u) = u.1 ∧ gradient d.mean (d.χ u) ≠ 0
  fibers : ∀ u ∈ d.box, ∀ v ∈ d.box, d.χ u = d.χ v ↔
    u.1 = v.1 ∧ (∃ i : ℤ, u.2.1 - v.2.1 = (i : ℝ) * d.L) ∧ SameAngle u.2.2 v.2.2
  central : d.slab 0 = leaf d.V d.s d.t₀
  meridian : ∃ a : E3, ‖a‖ = 1 ∧ inner ℝ a d.e = 0 ∧
    ∀ m : ℝ, ‖deriv (fun z => d.χ (0, z, 0)) m‖ = 1 ∧
      ∃ r z : ℝ, 0 < r ∧ d.χ (0, m, 0) = d.o + r • a + z • d.e
  rotation : ∀ r ∈ Set.Icc (-d.ε) d.ε, ∀ m φ : ℝ,
    d.χ (r, m, φ) = rotatePoint d.o d.e φ (d.χ (r, m, 0))
  flow : ∀ u ∈ d.box, fderiv ℝ d.χ u (1, 0, 0) =
    (‖gradient d.mean (d.χ u)‖ ^ 2)⁻¹ • gradient d.mean (d.χ u)
  maximum : ∀ τ ∈ Set.Ioc 0 d.ε,
    IsGreatest ((fun y => ‖d.departure y‖) '' d.slab τ) (d.F τ)

end FlatCollar

end QS
