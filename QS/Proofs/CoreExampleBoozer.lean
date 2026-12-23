module

public import QS.Proofs.CoreExampleStar

/-! Boozer charts of the rank-one field `rankOneField Ψ` of an axisymmetric primitive
(`QS.CoreExample.Axi`) in which the rotation about `north` is the longitude translation
(`HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1`).

In such a chart the toroidal Boozer row is always `(1, 1)` (`Axi.boozer_toroidal`) and the
strength is a function of the first angle alone (`Axi.phase_of_orbit`). So an equivariant
chart of a level is a primitive representation of phase `(1, 0)` once its poloidal row is
constant and the strength varies along it (`Axi.IsRotChart.rep`). -/

@[expose] public section

namespace QS.CoreExample

open Real FillingExample RotationExample

noncomputable section

namespace Axi

variable {A : Axi}

theorem orbit_point {X : ℝ × ℝ → E3}
    (horb : HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1) (u : ℝ × ℝ) :
    X u = rotatePoint 0 north u.2 (X (u.1, 0)) := by
  rw [(horb (u.1, 0)).2 u.2]
  congr 1
  ext <;> simp

theorem orbit_deriv {X : ℝ × ℝ → E3}
    (horb : HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1) (u : ℝ × ℝ) :
    fderiv ℝ X u (0, 1) = cross north (X u) := by
  have h := (horb u).1
  simp only [Int.cast_one, Int.cast_zero, one_smul] at h
  exact h.symm

/-- The toroidal Boozer row of the rank-one field is `(1, 1)`. -/
theorem boozer_toroidal (hA : A.Good) {X : ℝ × ℝ → E3}
    (horb : HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1)
    (hq : ∀ u, 0 < q (X u)) (hreg : ∀ u, gradient A.psi (X u) ≠ 0) :
    HasBoozerCoefficients (rankOneField A.psi) A.psi X (0, 1) 1 1 := by
  intro u
  dsimp only
  rw [orbit_deriv horb u, rankOneField_eq hA (hq u)]
  refine ⟨pairing_field (hq u).ne', ?_⟩
  rw [cross_field_K (hq u).ne', ← gradient_psi hA (hq u), real_inner_self_eq_norm_sq]
  exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 (hreg u)))

theorem norm_rotateVector_north (v : ℝ) (y : E3) : ‖rotateVector north v y‖ = ‖y‖ := by
  have h : ‖rotateVector north v y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq3, norm_sq_eq3, rotateVector_north]
    simp only [vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * sin_sq_add_cos_sq v
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem norm_field_rot (v : ℝ) (x : E3) :
    ‖A.field (rotatePoint 0 north v x)‖ = ‖A.field x‖ := by
  rw [field_rot, norm_rotateVector_north]

/-- In an equivariant chart the strength is a function of the first angle. -/
theorem phase_of_orbit (hA : A.Good) {X : ℝ × ℝ → E3}
    (horb : HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1)
    (hq : ∀ u, 0 < q (X u)) (hper : ∀ θ : ℝ, X (θ + 2 * π, 0) = X (θ, 0))
    (hvar : ∃ θ θ' : ℝ, ‖A.field (X (θ, 0))‖ ≠ ‖A.field (X (θ', 0))‖) :
    HasPrimitivePhase (rankOneField A.psi) X 1 0 (fun θ => ‖A.field (X (θ, 0))‖) := by
  refine ⟨by decide, fun θ => by dsimp only; rw [hper], hvar, fun u => ?_⟩
  rw [rankOneField_eq hA (hq u), orbit_point horb u, norm_field_rot]
  simp

/-- An equivariant chart of a level `S` of the rank-one field whose poloidal Boozer row is
constant. The joint-chart fields are those of `IsJointChart`. -/
structure IsRotChart (A : Axi) (S : Set E3) (X : ℝ × ℝ → E3) : Prop where
  contDiff : ContDiff ℝ 1 X
  range_eq : Set.range X = S
  fibers : ∀ u v : ℝ × ℝ, X u = X v ↔ SameAngle u.1 v.1 ∧ SameAngle u.2 v.2
  immersion : ∀ u : ℝ × ℝ, Function.Injective (fderiv ℝ X u)
  orbit : HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1
  poloidal : ∃ bθ cθ : ℝ, HasBoozerCoefficients (rankOneField A.psi) A.psi X (1, 0) bθ cθ

theorem varying_of_mem {S : Set E3} {X : ℝ × ℝ → E3} (hX : Set.range X = S)
    (horb : HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1)
    {x y : E3} (hx : x ∈ S) (hy : y ∈ S) (hne : ‖A.field x‖ ≠ ‖A.field y‖) :
    ∃ θ θ' : ℝ, ‖A.field (X (θ, 0))‖ ≠ ‖A.field (X (θ', 0))‖ := by
  rw [← hX] at hx hy
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨u.1, v.1, ?_⟩
  rwa [orbit_point horb u, orbit_point horb v, norm_field_rot, norm_field_rot] at hne

theorem IsRotChart.rep (hA : A.Good) {S : Set E3} {X : ℝ × ℝ → E3} (h : A.IsRotChart S X)
    (hq : ∀ x ∈ S, 0 < q x) (hreg : ∀ x ∈ S, gradient A.psi x ≠ 0)
    (hvar : ∃ x ∈ S, ∃ y ∈ S, ‖A.field x‖ ≠ ‖A.field y‖) :
    IsPrimitiveRepresentation S (rankOneField A.psi) A.psi X 1 0
      (fun θ => ‖A.field (X (θ, 0))‖) := by
  have hmem : ∀ u, X u ∈ S := fun u => h.range_eq ▸ Set.mem_range_self u
  have hq' : ∀ u, 0 < q (X u) := fun u => hq _ (hmem u)
  have hreg' : ∀ u, gradient A.psi (X u) ≠ 0 := fun u => hreg _ (hmem u)
  obtain ⟨bθ, cθ, hθ⟩ := h.poloidal
  obtain ⟨x, hx, y, hy, hne⟩ := hvar
  refine ⟨⟨h.contDiff, h.range_eq, h.fibers, h.immersion, bθ, 1, cθ, 1, hθ,
    boozer_toroidal hA h.orbit hq' hreg'⟩, phase_of_orbit hA h.orbit hq' (fun θ => ?_)
    (varying_of_mem h.range_eq h.orbit hx hy hne)⟩
  exact (h.fibers _ _).2 ⟨⟨1, by dsimp only; push_cast; ring⟩, ⟨0, by simp⟩⟩

variable {r b : ℝ}

theorem regular_star (hA : A.Good) (hstar : A.IsStar r) {x : E3}
    (hx : x ∈ A.starSolid r b \ Γ) : gradient A.psi x ≠ 0 := by
  have hq := hx.1.1
  rw [gradient_psi hA hq]
  intro h0
  have h0' := congrArg (fun w : E3 => w 0) h0
  have h1' := congrArg (fun w : E3 => w 1) h0
  have h2' := congrArg (fun w : E3 => w 2) h0
  simp only [vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2,
    PiLp.zero_apply] at h0' h1' h2'
  have hP : A.P x = 0 := by
    have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
    have : q x * A.P x = 0 := by
      rw [hqd]; linear_combination (x 0 / 2) * h0' + (x 1 / 2) * h1'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hq.ne'
    · exact h
  have hs := hstar (q x - 1) (x 2) (sq_ne_zero_of_not_Γ hx.2) (le_of_lt hx.1.2.1)
  rw [← P_eq_Pv, ← Z_eq_Zv, hP, h2'] at hs
  simp at hs

/-! ### Two midplane points of a level with different strength -/

theorem norm_field_mid_sq {s : ℝ} (hs : 0 < 1 + s) :
    ‖A.field !₂[√(1 + s), 0, 0]‖ ^ 2 = 1 / (1 + s) + 4 * A.d0 (1 + s) ^ 2 := by
  have hqx : q !₂[√(1 + s), 0, 0] = 1 + s := by
    rw [q_vec3, Real.sq_sqrt hs.le]; ring
  have hZ : A.Z !₂[√(1 + s), 0, 0] = 0 := by rw [Z_eq_Zv]; simp [Zv]
  have hP : A.P !₂[√(1 + s), 0, 0] = A.d0 (1 + s) := by
    rw [P_eq_Pv, hqx, add_sub_cancel_left]; simp [Pv]
  have hR : √(1 + s) ^ 2 = 1 + s := Real.sq_sqrt hs.le
  rw [norm_sq_eq3]
  simp only [field, hZ, hP, hqx, vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1,
    fin3_apply2, mul_zero, zero_mul, sub_zero, zero_add, zero_div]
  rw [div_pow, hR]
  field_simp
  ring

theorem norm_field_mid_ne {s₁ s₂ : ℝ} (h1 : 0 < s₁) (h2 : s₂ < 0) (h2' : 0 < 1 + s₂)
    (hd : 4 * A.d0 (1 + s₁) ^ 2 ≤ s₁ / (1 + s₁)) :
    ‖A.field !₂[√(1 + s₁), 0, 0]‖ ≠ ‖A.field !₂[√(1 + s₂), 0, 0]‖ := by
  intro h
  have h' : ‖A.field !₂[√(1 + s₁), 0, 0]‖ ^ 2 = ‖A.field !₂[√(1 + s₂), 0, 0]‖ ^ 2 := by rw [h]
  rw [norm_field_mid_sq (by linarith), norm_field_mid_sq h2'] at h'
  have e1 : 1 / (1 + s₁) + s₁ / (1 + s₁) = 1 := by field_simp
  have e2 : 1 < 1 / (1 + s₂) := by rw [lt_div_iff₀ h2']; linarith
  nlinarith [sq_nonneg (A.d0 (1 + s₂))]

theorem mid_mem_leaf (hr : r ^ 2 < 1) {s t : ℝ} (hs : s ^ 2 < r ^ 2) (hst : A.c0 (1 + s) = t)
    (ht : t < b) (hs0 : s ≠ 0) :
    !₂[√(1 + s), 0, 0] ∈ leaf (A.starSolid r b \ Γ) A.psi t := by
  have hs1 : 0 < 1 + s := by
    have := one_add_pos_of_sq (u := s) (by linarith) zero_le_one le_rfl
    simpa using this
  have hqx : q !₂[√(1 + s), 0, 0] = 1 + s := by
    rw [q_vec3, Real.sq_sqrt hs1.le]; ring
  have hz : (!₂[√(1 + s), 0, 0] : E3) 2 = 0 := by simp
  have hpsi : A.psi !₂[√(1 + s), 0, 0] = t := by
    rw [psi_eq_g, hqx, hz, add_sub_cancel_left]
    simpa [g] using hst
  refine ⟨⟨⟨by rw [hqx]; exact hs1, by rw [hqx, hz]; nlinarith, by rw [hpsi]; exact ht⟩,
    fun hΓ => hs0 ?_⟩, hpsi⟩
  have := hΓ.1
  rw [hqx] at this
  linarith

theorem continuousOn_c0_shift (hA : A.Good) {a c : ℝ} (ha : 0 < 1 + a) :
    ContinuousOn (fun s => A.c0 (1 + s)) (Set.Icc a c) :=
  hA.c_smooth.1.continuousOn.comp (continuous_const.add continuous_id).continuousOn
    fun s hs => show 0 < 1 + s by linarith [hs.1]

theorem exists_mid (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r) (hr : r ^ 2 < 1)
    (hbd : A.IsBoundary r b) {t : ℝ} (ht : t ∈ Set.Ioo 0 b) :
    (∃ s, 0 < s ∧ s < r ∧ A.c0 (1 + s) = t) ∧ ∃ s, -r < s ∧ s < 0 ∧ A.c0 (1 + s) = t := by
  have hr1 : r < 1 := by nlinarith
  have hf0 : A.c0 (1 + 0) = 0 := by rw [add_zero]; exact hc0
  have hfr : b ≤ A.c0 (1 + r) := by simpa [g] using hbd r 0 (by ring)
  have hfr' : b ≤ A.c0 (1 + -r) := by simpa [g] using hbd (-r) 0 (by ring)
  constructor
  · obtain ⟨s, hs, hfs⟩ : t ∈ (fun s => A.c0 (1 + s)) '' Set.Icc 0 r :=
      intermediate_value_Icc hr0.le (continuousOn_c0_shift hA (by linarith))
        ⟨by rw [hf0]; exact ht.1.le, by linarith [ht.2]⟩
    refine ⟨s, ?_, ?_, hfs⟩
    · rcases eq_or_lt_of_le hs.1 with h | h
      · simp only at hfs; rw [← h, hf0] at hfs; exact absurd hfs ht.1.ne
      · exact h
    · rcases eq_or_lt_of_le hs.2 with h | h
      · simp only at hfs; rw [← h, hfs] at hfr; exact absurd ht.2 (not_lt.2 hfr)
      · exact h
  · obtain ⟨s, hs, hfs⟩ : t ∈ (fun s => A.c0 (1 + s)) '' Set.Icc (-r) 0 :=
      intermediate_value_Icc' (by linarith) (continuousOn_c0_shift hA (by linarith))
        ⟨by rw [hf0]; exact ht.1.le, by linarith [ht.2]⟩
    refine ⟨s, ?_, ?_, hfs⟩
    · rcases eq_or_lt_of_le hs.1 with h | h
      · simp only at hfs; rw [h, hfs] at hfr'; exact absurd ht.2 (not_lt.2 hfr')
      · exact h
    · rcases eq_or_lt_of_le hs.2 with h | h
      · simp only at hfs; rw [h, hf0] at hfs; exact absurd hfs ht.1.ne
      · exact h

/-- Each level has midplane points on both sides of the core; the outer one is weaker if
`4 Ψ_t(1 + s, 0)² ≤ s / (1 + s)` there. -/
theorem varying_star (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r) (hr : r ^ 2 < 1)
    (hbd : A.IsBoundary r b) (hd : ∀ s, 0 < s → s < r → 4 * A.d0 (1 + s) ^ 2 ≤ s / (1 + s))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 b) :
    ∃ x ∈ leaf (A.starSolid r b \ Γ) A.psi t, ∃ y ∈ leaf (A.starSolid r b \ Γ) A.psi t,
      ‖A.field x‖ ≠ ‖A.field y‖ := by
  obtain ⟨⟨s₁, h1, h1r, hf1⟩, ⟨s₂, h2r, h2, hf2⟩⟩ := exists_mid hA hc0 hr0 hr hbd ht
  have hr1 : r < 1 := by nlinarith
  exact ⟨_, mid_mem_leaf hr (by nlinarith) hf1 ht.2 h1.ne', _,
    mid_mem_leaf hr (by nlinarith) hf2 ht.2 h2.ne,
    norm_field_mid_ne h1 h2 (by linarith) (hd s₁ h1 h1r)⟩

/-- The chart hypothesis of `rankOneGeometry_of_star` from an equivariant chart of each level
with constant poloidal Boozer row. -/
theorem chart_of_rotChart (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r) (hr : r ^ 2 < 1)
    (hstar : A.IsStar r) (hbd : A.IsBoundary r b)
    (hd : ∀ s, 0 < s → s < r → 4 * A.d0 (1 + s) ^ 2 ≤ s / (1 + s))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 b) {X : ℝ × ℝ → E3}
    (h : A.IsRotChart (leaf (A.starSolid r b \ Γ) A.psi t) X) :
    ∃ (X : ℝ × ℝ → E3) (c : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf (A.starSolid r b \ Γ) A.psi t) (rankOneField A.psi) A.psi
        X 1 0 c ∧ HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1 :=
  ⟨X, _, h.rep hA (fun _ hx => hx.1.1.1) (fun _ hx => regular_star hA hstar hx.1)
    (varying_star hA hc0 hr0 hr hbd hd ht), h.orbit⟩

end Axi

end

end QS.CoreExample
