module

public import QS.Proofs.RotationExampleFillings
public import QS.Defs.CoreAction

/-! Core data of the vertical rotation on the fillings of `AngularRigidity`, for later witnesses
(`statements/CoreActionExtension.md` and `statements/PrimitiveRanks.md`, Witnesses).

* `range_rot_Γ`: the orbit of any point of the unit circle is the whole circle.
* `hasCoreData_rot_smul`: `HasCoreData` at `F₀ = μ²`, `A₀ = μ > 0` for any extended rotation
  action (any label, interval and profiles) of an equivariant equilibrium equal to `μ K` on `Γ`;
  `hasCoreData_rot` is `μ = 1`.
* `hasCoreProducts_rot`: `HasCoreProducts` for the rotation whenever `B·K = 1` on `U` and the
  primitive is smooth, constant and critical on `Γ`. The product is the solid chart shifted
  in longitude, `ρ = Ψ - Ψ₀`, and the trajectory is the rotation itself.
* Instances: `hasCoreData_resonant`, `hasCoreData_varying`, `hasCoreProducts_resonant`,
  `hasCoreProducts_varying`. -/

@[expose] public section

namespace QS.RotationExample

open Real FillingExample
open scoped ContDiff

noncomputable section

/-! ### The axis as one orbit -/

theorem exists_angle_Γ {x : E3} (hx : x ∈ Γ) : ∃ c : ℝ, x = frame c 1 0 0 := by
  have hq : x 0 ^ 2 + x 1 ^ 2 = 1 := hx.1
  obtain ⟨c, h0, h1⟩ := exists_polar (a := x 0) (b := x 1) (by rw [hq]; exact one_ne_zero)
  rw [hq, Real.sqrt_one, one_mul] at h0 h1
  refine ⟨c, ext3 ?_ ?_ ?_⟩
  · rw [frame_apply0, h0]; ring
  · rw [frame_apply1, h1]; ring
  · rw [frame_apply2, hx.2]

theorem range_rot_Γ {x : E3} (hx : x ∈ Γ) :
    Set.range (fun v => rotatePoint 0 north v x) = Γ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, rfl⟩; exact mem_Γ_rot hx
  · intro y hy
    obtain ⟨a, rfl⟩ := exists_angle_Γ hx
    obtain ⟨b, rfl⟩ := exists_angle_Γ hy
    refine ⟨b - a, ?_⟩
    simp only [rot_frame]
    congr 1; ring

theorem ne_zero_of_mem_Γ {x : E3} (hx : x ∈ Γ) : x ≠ 0 := by
  intro h
  have : q x = 0 := by simp [q, h]
  rw [hx.1] at this
  exact one_ne_zero this

theorem pairing_of_on_Γ {B : E3 → E3} {x : E3} (hx : x ∈ Γ) (hBx : B x = cross north x) :
    angularPairing B (cross north) x = 1 := by
  simp only [angularPairing]
  rw [hBx, cross_north_apply, inner_eq3]
  simp only [fin3_apply0, fin3_apply1, fin3_apply2]
  have hq : x 0 ^ 2 + x 1 ^ 2 = 1 := hx.1
  linear_combination hq

/-! ### Core data -/

theorem pairing_of_on_Γ_smul {B : E3 → E3} {x : E3} {μ : ℝ} (hx : x ∈ Γ)
    (hBx : B x = μ • cross north x) : angularPairing B (cross north) x = μ := by
  have h := pairing_of_on_Γ (B := cross north) hx rfl
  simp only [angularPairing] at h ⊢
  rw [hBx, real_inner_smul_left, h, mul_one]

/-- **`HasCoreData` for the vertical rotation** at `F₀ = μ²`, `A₀ = μ > 0`, for any extended
rotation action (any label, interval and profiles) of an equivariant equilibrium that equals
`μ K` on the unit circle. -/
theorem hasCoreData_rot_smul {B : E3 → E3} {p s Ψ : E3 → ℝ} {I : Set ℝ} {A a : ℝ → ℝ}
    {Ψ₀ μ : ℝ} (hμ : 0 < μ)
    (hext : IsExtendedAngularAction U Γ B s I (rotatePoint 0 north) (cross north) Ψ A a)
    (heq : IsEquilibrium U B p)
    (hrot : ∀ x ∈ U, ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x))
    (hBΓ : ∀ x ∈ Γ, B x = μ • cross north x) (p₀ : ℝ) (hp : ∀ x ∈ Γ, p x = p₀)
    (hdp : ∀ x ∈ Γ, fderiv ℝ p x = 0) (hval : ∀ x ∈ Γ, Ψ x = Ψ₀)
    (hcrit : ∀ x ∈ Γ, fderiv ℝ Ψ x = 0) :
    HasCoreData U Γ B p s I (rotatePoint 0 north) (cross north) Ψ A a (μ ^ 2) μ Ψ₀ := by
  have hBd : ∀ x ∈ U, DifferentiableAt ℝ B x := fun x hx =>
    (heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds hx)).differentiableAt (by simp)
  exact {
    extended := hext
    strength_invariant := fun x hx v => strengthSq_equivariant (hrot x hx) v
    field_invariant := fun x hx v => field_invariant_rot (hrot x hx) v
    volume_invariant := fun x _ v => det_fderiv_rot v x
    commute := fun x hx => lieBracket_equivariant (hBd x hx) (hrot x hx)
    solenoidal := fun x _ => divergence_cross_north x
    axial := hasAxialStrength_of_smul hμ.ne' heq hrot hBΓ p₀ hp hdp
    curvature_pos := fun x hx => by
      rw [(axial_of_equivariant_smul hμ.ne' (hBd x (Γ_subset_U hx)) (hrot x (Γ_subset_U hx))
        (hBΓ x hx) hx.1 hx.2).2.2, norm_neg]
      exact norm_pos_iff.2 (ne_zero_of_mem_Γ hx)
    orbit := fun x hx => range_rot_Γ hx
    pairing_pos := hμ
    pairing := fun x hx => pairing_of_on_Γ_smul hx (hBΓ x hx)
    generator := fun x hx => by
      rw [hBΓ x hx, smul_smul, show μ / μ ^ 2 * μ = 1 by field_simp, one_smul]
    value := hval
    critical := hcrit }

/-- **`HasCoreData` for the vertical rotation** at `F₀ = A₀ = 1`, for any extended rotation action
of an equivariant equilibrium that equals `K` on the unit circle. -/
theorem hasCoreData_rot {B : E3 → E3} {p s Ψ : E3 → ℝ} {I : Set ℝ} {A a : ℝ → ℝ} {Ψ₀ : ℝ}
    (hext : IsExtendedAngularAction U Γ B s I (rotatePoint 0 north) (cross north) Ψ A a)
    (heq : IsEquilibrium U B p)
    (hrot : ∀ x ∈ U, ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x))
    (hBΓ : ∀ x ∈ Γ, B x = cross north x) (p₀ : ℝ) (hp : ∀ x ∈ Γ, p x = p₀)
    (hdp : ∀ x ∈ Γ, fderiv ℝ p x = 0) (hval : ∀ x ∈ Γ, Ψ x = Ψ₀)
    (hcrit : ∀ x ∈ Γ, fderiv ℝ Ψ x = 0) :
    HasCoreData U Γ B p s I (rotatePoint 0 north) (cross north) Ψ A a 1 1 Ψ₀ := by
  have h := hasCoreData_rot_smul one_pos hext heq hrot
    (fun x hx => by rw [one_smul]; exact hBΓ x hx) p₀ hp hdp hval hcrit
  rwa [one_pow] at h

theorem fderiv_neg_s_on_Γ {x : E3} (hx : x ∈ Γ) : fderiv ℝ (-s) x = 0 := by
  apply fderiv_eq_zero_of_gradient
  rw [gradient_neg_s]
  simp [K, hx.1, hx.2]

theorem neg_s_on_Γ {x : E3} (hx : x ∈ Γ) : (-s) x = 0 := by
  rw [Pi.neg_apply, (s_eq_zero_iff x).2 hx, neg_zero]

theorem hasCoreData_resonant (p₀ : ℝ) :
    HasCoreData U Γ resonant (fun _ => p₀) s I (rotatePoint 0 north) (cross north)
      (fun _ => 0) (fun _ => 1) (fun _ => 0) 1 1 0 :=
  hasCoreData_rot extended_resonant (isEquilibrium_resonant p₀) (fun x _ v => resonant_rot v x)
    (fun _ hx => resonant_on_Γ hx) p₀ (fun _ _ => rfl) (fun _ _ => fderiv_const_apply p₀)
    (fun _ _ => rfl) (fun _ _ => fderiv_const_apply 0)

theorem hasCoreData_varying (p₀ : ℝ) :
    HasCoreData U Γ varying (pressure p₀) s I (rotatePoint 0 north) (cross north)
      (-s) (fun _ => 1) (fun _ => -1) 1 1 0 :=
  hasCoreData_rot extended_varying (isEquilibrium_varying p₀) (fun x _ v => varying_rot v x)
    (fun _ hx => varying_on_Γ hx) p₀ (fun x hx => by simp [pressure, (s_eq_zero_iff x).2 hx])
    (fun _ hx => fderiv_eq_zero_of_gradient (gradient_pressure_on_Γ p₀ hx))
    (fun _ hx => neg_s_on_Γ hx) (fun _ hx => fderiv_neg_s_on_Γ hx)

/-! ### Orbit products -/

theorem shift_mem {u : ℝ × ℝ × ℝ} (c : ℝ) (hu : u ∈ solidCover) : u + (c, 0, 0) ∈ solidCover := by
  simpa [solidCover] using hu

/-- The solid chart, shifted in longitude so that it starts at `frame c 1 0 0`. -/
def shiftedSolid (c : ℝ) (u : ℝ × ℝ × ℝ) : E3 := solidChart (u + (c, 0, 0))

theorem image_shiftedSolid (c : ℝ) : shiftedSolid c '' solidCover = U := by
  rw [← image_solidChart]
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨_, shift_mem c hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u + (-c, 0, 0), shift_mem (-c) hu, ?_⟩
    simp only [shiftedSolid]
    congr 1
    ext <;> simp

/-- The shifted solid chart is an orbit product of the rotation through `frame c 1 0 0`. -/
theorem isOrbitProduct_shiftedSolid (c : ℝ) :
    IsOrbitProduct U (rotatePoint 0 north) (frame c 1 0 0) (shiftedSolid c) where
  smooth := by
    have h := (contDiffOn_solidChart.of_le le_top : ContDiffOn ℝ ∞ solidChart solidCover)
    exact h.comp (contDiff_id.add contDiff_const).contDiffOn fun u hu => shift_mem c hu
  isOpen := by rw [image_shiftedSolid]; exact isOpen_U
  subset := by rw [image_shiftedSolid]
  base := by
    simp only [shiftedSolid, solidChart, solidR]
    simp
  bijective_deriv u hu := by
    have e : fderiv ℝ (shiftedSolid c) u = fderiv ℝ solidChart (u + (c, 0, 0)) :=
      fderiv_comp_add_right (f := solidChart) (c, 0, 0)
    rw [e]
    exact bijective_fderiv_solidChart (shift_mem c hu)
  fibers u hu w hw := by
    simp only [shiftedSolid]
    rw [solidChart_eq_iff (shift_mem c hu) (shift_mem c hw)]
    simp only [Prod.snd_add, Prod.fst_add, Prod.mk_zero_zero, add_zero, SameAngle,
      add_sub_add_right_eq_sub]
  equivariant z _ v t := by
    simp only [shiftedSolid, solidChart, solidR, Prod.mk_add_mk, rot_frame]
    congr 1; ring

/-- **`HasCoreProducts` for the vertical rotation** when `B·K = 1` on `U` and the primitive is
smooth on `U`, constant and critical on `Γ`. -/
theorem hasCoreProducts_rot {B : E3 → E3} {Ψ : E3 → ℝ} {Ψ₀ : ℝ}
    (hpair : ∀ y ∈ U, angularPairing B (cross north) y = 1) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hval : ∀ x ∈ Γ, Ψ x = Ψ₀) (hcrit : ∀ x ∈ Γ, fderiv ℝ Ψ x = 0) :
    HasCoreProducts U Γ B (rotatePoint 0 north) (cross north) Ψ := by
  intro x hx
  obtain ⟨c, rfl⟩ := exists_angle_Γ hx
  refine ⟨shiftedSolid c, fun y => Ψ y - Ψ₀, isOrbitProduct_shiftedSolid c, ?_⟩
  dsimp only
  rw [image_shiftedSolid]
  refine ⟨Γ_subset_U, fun y hy => by rw [hpair y hy]; exact one_pos,
    hΨ.sub contDiffOn_const, fun y hy => ⟨by rw [hval y hy, sub_self], ?_⟩,
    fun y hy => by rw [hpair y hy, one_smul, fderiv_sub_const], ?_, fun y hy => ?_⟩
  · rw [fderiv_sub_const, hcrit y hy]
  · refine (contDiff_cross_north.contDiffOn (s := U)).congr fun y hy => ?_
    rw [hpair y hy, inv_one, one_smul]
  · have hq : q y ≠ 0 := q_ne_zero_of_mem_U hy
    rw [hpair y hy]
    simp only [div_one, mul_one]
    refine ⟨fun t => ⟨rot_mem_U hy, ?_⟩, (rot_eq_self_iff hq _).2 ⟨1, by ring⟩,
      fun t ht hyt => ?_⟩
    · rw [hpair _ (rot_mem_U hy), inv_one, one_smul]
      exact hasDerivAt_rot y t
    · obtain ⟨k, hk⟩ := (rot_eq_self_iff hq t).1 hyt
      have hk0 : (0 : ℝ) < k := by
        by_contra h
        have h' : (k : ℝ) ≤ 0 := not_lt.1 h
        nlinarith [pi_pos]
      have hk1 : (1 : ℝ) ≤ k := by
        have : (0 : ℤ) < k := Int.cast_pos.1 hk0
        exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      nlinarith [pi_pos]

theorem hasCoreProducts_resonant :
    HasCoreProducts U Γ resonant (rotatePoint 0 north) (cross north) (fun _ => 0) :=
  hasCoreProducts_rot (Ψ₀ := 0) (fun _ hy => pairing_resonant (q_ne_zero_of_mem_U hy))
    contDiffOn_const (fun _ _ => rfl) (fun _ _ => fderiv_const_apply 0)

theorem hasCoreProducts_varying :
    HasCoreProducts U Γ varying (rotatePoint 0 north) (cross north) (-s) :=
  hasCoreProducts_rot (Ψ₀ := 0) (fun _ hy => pairing_varying (q_ne_zero_of_mem_U hy))
    (contDiff_s _).neg.contDiffOn (fun _ hx => neg_s_on_Γ hx) (fun _ hx => fderiv_neg_s_on_Γ hx)

/-- The product clause of the `CoreActionExtension` witness, for every constant `C` (`Ψ = -s - C`,
`Ψ₀ = -C`). -/
theorem hasCoreProducts_varying_sub (C : ℝ) :
    HasCoreProducts U Γ varying (rotatePoint 0 north) (cross north) (fun x => -s x - C) :=
  hasCoreProducts_rot (Ψ₀ := -C) (fun _ hy => pairing_varying (q_ne_zero_of_mem_U hy))
    ((contDiff_s _).neg.sub contDiff_const).contDiffOn
    (fun x hx => by simp [(s_eq_zero_iff x).2 hx])
    (fun x hx => by
      rw [fderiv_sub_const]
      exact fderiv_neg_s_on_Γ hx)

end

end QS.RotationExample
