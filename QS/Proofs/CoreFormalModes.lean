module

public import QS.Proofs.CoreFormalCurl

/-! Real-variable elimination of the possible resonance in the homogeneous curl equation
(`Shape.row`). For the homogeneous degree d defect, only vertical degrees 0 and 1 need
attention. For d=1 differentiate the last transport row once. This yields a scalar homogeneous
equation for the shear multiplied by the vertical slope of p. For d≥2 the degree 2 row
suffices. No division by this slope is needed. -/

@[expose] public section
noncomputable section
namespace QS.CoreFormal.Tube.Rows

variable {F : Tube} {R : F.Rows} {d : ℕ}

theorem At.constant_x (s : R.At d) (hd : 0 < d) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.D (F.X R.p)) = 0 := by
  rw [← F.XD]
  exact (s.dp.X (k := d) le_rfl).val hd hx

theorem At.constant_y (s : R.At d) (hd : 0 < d) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.D (F.Y R.p)) = 0 := by
  rw [← F.YD]
  exact (s.dp.Y (k := d) le_rfl).val hd hx

namespace Shape

theorem radial_row (s : R.Shape d) {x : E3} (hx : x ∈ F.Γ) :
    R.τ * F.ev x (F.D (F.J (d+1) 0 R.z)) +
      ((d : ℝ)+2) * F.ev x (F.X R.p) * F.ev x (F.J (d+1) 0 R.z) =
      R.ρ * R.τ * F.ev x (F.D (F.J d 0 R.h)) := by
  simpa only [Nat.cast_zero, zero_mul, add_zero] using s.row (i := d) (j := 0) rfl hx

theorem mixed_row (s : R.Shape (d+1)) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.Y R.p) * F.ev x (F.J (d+2) 0 R.z) =
      R.ρ * R.τ * F.ev x (F.D (F.J d 1 R.h)) := by
  have h0 : ∀ y ∈ F.Γ, F.ev y (F.J (d+1) 1 R.z) = 0 :=
    fun _ hy => s.zero_y rfl (by decide) hy
  have h := s.row (i := d) (j := 1) rfl hx
  rw [F.D_zero h0 hx, h0 x hx] at h
  simpa using h

/-- The exceptional linear defect (quadratic shear). -/
theorem linear (s : R.Shape 1) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.Y R.p) * F.ev x (F.J 2 0 R.z) = 0 := by
  have ha : ∀ y ∈ F.Γ, F.ev y (F.D (F.X R.p)) = 0 :=
    fun _ hy => s.toAt.constant_x (by decide) hy
  have hb : ∀ y ∈ F.Γ, F.ev y (F.D (F.Y R.p)) = 0 :=
    fun _ hy => s.toAt.constant_y (by decide) hy
  have hg : ∀ y ∈ F.Γ, F.ev y (F.D R.g) = 0 := by
    intro y hy
    have h := F.along hy R.g 0
    have he : (fun t => F.ev (circ F.o F.n y t) R.g) = fun _ => R.ρ :=
      funext fun t => R.gv _ (circ_mem F.circle hy t)
    rw [he, circ_zero] at h
    exact h.unique (hasDerivAt_const 0 _)
  have eq : ∀ y ∈ F.Γ, F.ev y (F.Y R.p * F.J 2 0 R.z +
      R.g * (F.Y R.p * F.J 1 0 R.h - F.X R.p * F.J 0 1 R.h)) = 0 := by
    intro y hy
    have ht := s.toAt.transport (i := 0) (j := 1) rfl hy
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_sub, neg_mul, add_zero,
      Nat.sub_self, Nat.zero_add] at ht
    simp only [map_add, map_mul, map_sub, R.gv y hy]
    linear_combination s.mixed_row hy + R.ρ * ht
  rw [← map_mul]
  apply (s.z_exact.mul hb).kill R.τ_ne (F.X R.p) _ hx
  intro y hy
  have he := F.D_zero eq hy
  simp only [map_add, map_sub, F.D_mul, map_mul, ha y hy, hb y hy, hg y hy, R.gv y hy,
    zero_mul, zero_add] at he
  rw [F.D_mul, map_add, map_mul, map_mul, map_mul, hb y hy, zero_mul, zero_add]
  have hr := s.radial_row hy
  norm_num at hr
  linear_combination (R.τ * he + F.ev y (F.Y R.p) * hr - F.ev y (F.X R.p) * s.mixed_row hy) / 2

/-- For d≥2 the twice vertical row of transport sets b p₁ to zero,
where b = Y p and p₁ is the once vertical defect coefficient. -/
theorem twice (s : R.Shape (d+2)) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.Y R.p) * F.ev x (F.J (d+1) 1 R.h) = 0 := by
  have hz : ∀ y ∈ F.Γ, F.ev y (F.J d 2 R.h) = 0 := fun _ hy => s.high rfl le_rfl hy
  have ht := s.toAt.transport (i := d) (j := 2) rfl hx
  rw [F.D_zero hz hx, hz x hx] at ht
  have h3 : (d : ℝ) * F.ev x (F.X R.q) * F.ev x (F.J (d-1) 3 R.h) = 0 := by
    by_cases h : d = 0
    · simp [h]
    rw [s.high (i := d-1) (j := 3) (by omega) (by decide) hx, mul_zero]
  rw [h3] at ht
  norm_num at ht
  exact mul_eq_zero.mpr ht

theorem once (s : R.Shape (d+1)) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.J d 1 R.h) = 0 := by
  apply (s.toAt.h_exact d 1 rfl).stationary _ hx
  intro y hy
  have he := s.mixed_row hy
  by_cases hb : F.ev y (F.Y R.p) = 0
  · rw [hb, zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero R.ρ_ne R.τ_ne)
  cases d with
  | zero =>
    rw [s.linear hy] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero R.ρ_ne R.τ_ne)
  | succ d =>
    have hf : ∀ w ∈ F.Γ, F.ev w (F.Y R.p * F.J (d+1) 1 R.h) = 0 :=
      fun _ hw => by rw [map_mul, s.twice hw]
    have h := F.D_zero hf hy
    rw [F.D_mul, map_add, map_mul, map_mul, s.toAt.constant_y (by omega) hy, zero_mul,
      zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hb

theorem pure (s : R.Shape d) {x : E3} (hx : x ∈ F.Γ) : F.ev x (F.J d 0 R.h) = 0 := by
  cases d with
  | zero => exact R.h0.val (by decide) hx
  | succ d =>
    apply (s.toAt.h_exact (d+1) 0 rfl).kill R.τ_ne ((d+1 : ℕ) * F.X R.p) _ hx
    intro y hy
    have h := s.toAt.transport (i := d+1) (j := 0) rfl hy
    simpa [s.once hy] using h

theorem shear_zero (s : R.Shape d) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.J (d+1) 0 R.z) = 0 := by
  apply s.z_exact.kill R.τ_ne (((d : F.S) + 2) * F.X R.p) _ hx
  intro y hy
  have h := s.radial_row hy
  rw [F.D_zero (fun _ hw => s.pure hw) hy, mul_zero] at h
  simpa only [map_mul, map_add, map_ofNat, map_natCast] using h

theorem step (s : R.Shape d) : R.At (d+1) := by
  refine ⟨s.u', s.v', s.z.up ?_, s.h.up ?_⟩
  · intro i j hij x hx
    by_cases hj : j = 0
    · subst j
      rw [show i = d+1 by omega]
      exact s.shear_zero hx
    exact s.zero_y hij (by omega) hx
  · intro i j hij x hx
    subst d
    match j with
    | 0 => exact s.pure hx
    | 1 => exact s.once hx
    | j+2 => exact s.high rfl (by omega) hx

end Shape

theorem all (R : F.Rows) (d : ℕ) : R.At d := by
  induction d with
  | zero => exact ⟨R.u0, R.v0, R.z0, ord_zero _⟩
  | succ d ih => exact ih.shape.step

end QS.CoreFormal.Tube.Rows
