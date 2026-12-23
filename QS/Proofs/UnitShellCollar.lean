module

public import QS.Proofs.UnitShell
public import QS.Defs.FlatCollar
import QS.Proofs.UnitShellFamily

/-! From a valid `UnitShell`, build the rotational collar of `unitStrengthCollar`
(`QS/Proofs/FlatFrontierEstimates_witness.lean`): the band, the flux label, the rotation action,
the joint family and the reference chart. Axis `north` through `0`; label and reference flux `Ψ`;
speed `w = 1`; `l = 0`; `W = V`; `ε = δ/2`; `F = 0`. -/

namespace QS

open scoped ContDiff
open FillingExample RotationExample UnitShell

/-- The geometric part: a valid analytic shell gives the unit-strength collar. -/
public theorem UnitShell.Valid.collar {S : UnitShell} (hS : S.Valid) :
    ∃ d : FlatCollar, d.Valid ∧ d.t₀ = 0 ∧ Set.EqOn d.s d.Ψ d.V ∧
      Set.EqOn d.Z (rotationField d.o d.e) d.V ∧
      ∀ x ∈ d.V, strengthSq d.B x = 1 ∧ angularPairing d.B d.Z x ≠ 0 := by
  obtain ⟨X, hX, horb⟩ := hS.family
  have hJ : ∀ u ∈ (FlatCollar.box ⟨S.V, S.B, S.pres, S.Ψ, S.J, X, 1, 0, rotatePoint 0 north,
      rotationField 0 north, 0, north, 0, fun _ => 1, S.Ψ, S.A, 0, S.V, S.χ, S.L, S.δ / 2, 0⟩),
      u.1 ∈ S.J := by
    intro u hu
    have h1 := hu.1.1
    have h2 := hu.1.2
    have hδ := hS.width
    exact ⟨by linarith, by linarith⟩
  have hdep : (rotationField 0 north - rotationField 0 north : E3 → E3) = 0 := sub_self _
  refine ⟨⟨S.V, S.B, S.pres, S.Ψ, S.J, X, 1, 0, rotatePoint 0 north, rotationField 0 north, 0,
    north, 0, fun _ => 1, S.Ψ, S.A, 0, S.V, S.χ, S.L, S.δ / 2, 0⟩, ?_, rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun x hx => ⟨hS.strength_B hx, by
      change angularPairing S.B (rotationField 0 north) x ≠ 0
      rw [hS.pairing_B hx]
      exact hS.pairing _ (hS.mem_J hx)⟩⟩
  have hq : ∀ x ∈ S.V, q x ≠ 0 := fun x hx => (hS.q_pos hx).ne'
  have hact : IsFreeCircleAction S.V (rotatePoint 0 north) (rotationField 0 north) := by
    have e : rotationField 0 north = cross north := funext rotationField_north
    rw [e]
    exact isFreeCircleAction_rot (fun v x hx => rot_mem_V hx v) hq
  have hunit : ‖north‖ = 1 := by
    rw [norm_eq3]; simp [north]
  have h0 : (0 : ℝ) ∈ S.J := ⟨neg_lt_zero.mpr hS.width, hS.width⟩
  refine
    { frontier :=
        { band := ⟨hS.equilibrium, hS.label⟩
          quasisymmetric := fun t ht => ?_
          translation := ⟨hX, by show Nat.Coprime 1 0; exact Nat.coprime_one_left 0, hact, horb⟩
          unit := hunit
          mem := h0
          known := Or.inl fun _ _ _ _ => rfl }
      below := fun _ _ _ _ => rfl
      speed := contDiffOn_const
      positive := fun _ _ => one_pos
      primitive := hS.primitive
      radial := ⟨id, contDiffOn_id, fun t _ => hasDerivAt_id t, fun _ _ => rfl⟩
      centered := fun _ hx => hx.2
      profile := by
        change ContDiffOn ℝ ∞ S.A (S.Ψ '' S.V)
        rw [hS.image_Ψ]
        exact hS.smooth_A
      pairing := fun x hx => hS.pairing_B hx
      smooth_l := contDiffOn_const
      form := fun x hx ξ => by
        change lieMagneticForm S.B (rotationField 0 north) x ξ = 0 * _
        rw [zero_mul, hS.lieForm_B hx]
      op := hS.isOpen_V
      sub := subset_rfl
      stable := fun y hy φ => rot_mem_V hy φ
      off_axis := fun y hy => by
        rw [rotationField_north]
        exact fun h => hq y hy ((cross_north_eq_zero_iff y).1 h)
      width := half_pos hS.width
      length := hS.length
      chart := fun u hu => by
        change ContDiffAt ℝ ∞ S.χ u ∧ Function.Bijective (fderiv ℝ S.χ u) ∧ S.χ u ∈ S.V ∧
          actionMean (rotatePoint 0 north) S.Ψ (S.χ u) = u.1 ∧
            gradient (actionMean (rotatePoint 0 north) S.Ψ) (S.χ u) ≠ 0
        rw [mean_eq]
        exact ⟨hS.contDiffAt_χ (hJ u hu), hS.bijective_χ (hJ u hu), hS.χ_mem (hJ u hu),
          hS.Ψ_χ (hJ u hu), hS.gradient_ne (hS.χ_mem (hJ u hu))⟩
      fibers := fun u hu v hv => hS.fibers_χ (hJ u hu) (hJ v hv)
      central := ?_
      meridian := hS.meridian_χ
      rotation := fun r _ m φ => χ_rotation r m φ
      flow := fun u hu => by
        change fderiv ℝ S.χ u (1, 0, 0) =
          (‖gradient (actionMean (rotatePoint 0 north) S.Ψ) (S.χ u)‖ ^ 2)⁻¹ •
            gradient (actionMean (rotatePoint 0 north) S.Ψ) (S.χ u)
        rw [mean_eq]
        exact hS.flow_χ (hJ u hu)
      maximum := fun τ hτ => ?_ }
  · -- quasisymmetry with constant strength
    refine ⟨X t, 1, 0, fun _ => 1, (hX.chart t ht), Nat.coprime_one_left 0, contDiff_const,
      fun _ => rfl, fun u => ?_⟩
    have hmem : X t u ∈ S.V := by
      have := (hX.chart t ht).range_eq
      have hu : X t u ∈ Set.range (X t) := ⟨u, rfl⟩
      rw [this] at hu
      exact hu.1
    have h1 := hS.strength_B hmem
    rw [strengthSq, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h1
    exact h1
  · -- the central slab is the leaf
    change S.χ '' (Set.Icc 0 0 ×ˢ Set.univ) = leaf S.V S.Ψ 0
    rw [hS.leaf_eq h0, Set.Icc_self]
    ext x
    constructor
    · rintro ⟨⟨r, m⟩, ⟨hr, -⟩, rfl⟩
      obtain rfl : r = 0 := hr
      exact ⟨m, rfl⟩
    · rintro ⟨m, rfl⟩
      exact ⟨(0, m), ⟨rfl, trivial⟩, rfl⟩
  · -- zero departure
    change IsGreatest ((fun y => ‖(rotationField 0 north - rotationField 0 north) y‖) ''
      (S.χ '' (Set.Icc 0 τ ×ˢ Set.univ))) 0
    rw [hdep]
    refine ⟨⟨S.χ (0, 0, 0), ⟨(0, 0, 0), ⟨⟨le_rfl, hτ.1.le⟩, trivial⟩, rfl⟩, by simp⟩, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    simp

end QS
