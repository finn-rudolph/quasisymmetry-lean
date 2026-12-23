module

public import QS.Proofs.UnitShellChart
public import QS.Proofs.UnitShellEquilibrium
public import QS.Proofs.UnitShellBoozer
import QS.Proofs.FillingExampleBoozer
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The joint (Boozer) family of a `UnitShell`, translated by the rotation.

On the level `ψ = t` take a Boozer poloidal parametrization `θ ↦ W (t, θ)` of the meridian curve
and a toroidal shift `ν (t, θ)`; the chart is `X t (θ, ζ) = lift (W (t, θ)) (ζ + ν (t, θ))`.
With `κ(w) = (ψ_z w₁ - ψ_ρ w₂)/ρ = ⟨B, w⟩` for meridian vectors `w`, the Boozer rows are
`⟨B, ∂_θX⟩ = κ(W_θ) + ν_θ A`, `⟨∇Ψ, B × ∂_θX⟩/|∇Ψ|² = (-A κ(W_θ) + ν_θ |∇ψ|²)/|∇ψ|²`,
`⟨B, ∂_ζX⟩ = A` and `1`. The 2-D reparametrization is `UnitShell.Valid.boozer`
(`UnitShellBoozer.lean`). -/

@[expose] public section

namespace QS.UnitShell

open FillingExample RotationExample
open scoped ContDiff

variable {S : UnitShell}

/-- The azimuthal vector at `lift y φ`. -/
theorem cross_north_lift (y : ℝ × ℝ) (φ : ℝ) :
    cross north (lift y φ) = !₂[-(y.1 * Real.sin φ), y.1 * Real.cos φ, 0] := by
  rw [cross_north_apply]
  apply ext3 <;> simp [lift]

theorem hasDerivAt_lift2 {c : ℝ → ℝ × ℝ} {c' : ℝ × ℝ} {a : ℝ → ℝ} {a' z : ℝ}
    (hc : HasDerivAt c c' z) (ha : HasDerivAt a a' z) :
    HasDerivAt (fun z => lift (c z) (a z))
      (lift c' (a z) + a' • cross north (lift (c z) (a z))) z := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z hc
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z hc
  have hcos := (Real.hasDerivAt_cos (a z)).comp z ha
  have hsin := (Real.hasDerivAt_sin (a z)).comp z ha
  refine (hasDerivAt_vec3 (h1.mul hcos) (h1.mul hsin) h2).congr_deriv ?_
  rw [cross_north_lift]
  apply ext3 <;> simp [lift] <;> ring

/-- `⟨B, lift w φ⟩ = κ(w)` at `lift y φ`. -/
theorem Valid.inner_B_lift (hS : S.Valid) {y : ℝ × ℝ} (hy : y ∈ S.D) (w : ℝ × ℝ) (φ : ℝ) :
    inner ℝ (S.B (lift y φ)) (lift w φ) = S.kappa y w := by
  have hρ := hS.radius y hy
  have hx : lift y φ ∈ S.V := by show merid (lift y φ) ∈ S.D; rw [merid_lift hρ.le]; exact hy
  have hsc := Real.sin_sq_add_cos_sq φ
  rw [hS.B_eq hx, inner_eq3, merid_lift hρ.le, q_lift, Real.sqrt_sq hρ.le, kappa]
  simp only [lift, vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
  first
  | (linear_combination (norm := skip) (w.1 * dz S.ψ y / y.1) * hsc
     field_simp
     ring)
  | (linear_combination (norm := skip) (-(w.1 * dz S.ψ y / y.1)) * hsc
     field_simp
     ring)

/-- `⟨∇Ψ, B × lift w φ⟩ = -A κ(w)` at `lift y φ`. -/
theorem Valid.inner_grad_cross_lift (hS : S.Valid) {y : ℝ × ℝ} (hy : y ∈ S.D) (w : ℝ × ℝ)
    (φ : ℝ) :
    inner ℝ (gradient S.Ψ (lift y φ)) (cross (S.B (lift y φ)) (lift w φ)) =
      -(S.A (S.ψ y) * S.kappa y w) := by
  have hρ := hS.radius y hy
  have hx : lift y φ ∈ S.V := by show merid (lift y φ) ∈ S.D; rw [merid_lift hρ.le]; exact hy
  have hsc := Real.sin_sq_add_cos_sq φ
  rw [hS.B_eq hx, hS.gradient_Ψ hx, inner_eq3, merid_lift hρ.le, q_lift, Real.sqrt_sq hρ.le, kappa,
    show S.Ψ (lift y φ) = S.ψ y by simp only [Ψ, merid_lift hρ.le]]
  simp only [lift, cross_apply0, cross_apply1, cross_apply2, vec3_apply0, vec3_apply1,
    vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
  first
  | (linear_combination (norm := skip)
      (-(S.A (S.ψ y) * (dz S.ψ y * w.1 - dρ S.ψ y * w.2) / y.1)) * hsc
     field_simp
     ring)
  | (linear_combination (norm := skip)
      (S.A (S.ψ y) * (dz S.ψ y * w.1 - dρ S.ψ y * w.2) / y.1) * hsc
     field_simp
     ring)

theorem sameAngle_add_right {a b c : ℝ} : SameAngle (a + c) (b + c) ↔ SameAngle a b := by
  simp only [SameAngle, add_sub_add_right_eq_sub]

theorem Valid.family (hS : S.Valid) : ∃ X : ℝ → ℝ × ℝ → E3,
    IsJointFamily S.V S.B S.Ψ S.J X ∧
      ∀ t ∈ S.J, HasAngularOrbit (rotatePoint 0 north) (rotationField 0 north) (X t) 1 0 1 := by
  obtain ⟨W, ν, hW, hν, hprop⟩ := hS.boozer
  have hstrip : IsOpen S.strip := isOpen_Ioo.prod isOpen_univ
  -- facts on one level
  have hWD : ∀ t ∈ S.J, ∀ θ, W (t, θ) ∈ S.D ∧ S.ψ (W (t, θ)) = t := by
    intro t ht θ
    obtain ⟨m, hm⟩ : W (t, θ) ∈ Set.range (fun m => S.Y (t, m)) := by
      rw [← (hprop t ht).1]; exact ⟨θ, rfl⟩
    simp only at hm
    rw [← hm]
    exact ⟨hS.Y_mem ht, hS.level t ht m⟩
  have hWa : ∀ t ∈ S.J, ∀ θ, HasFDerivAt W (fderiv ℝ W (t, θ)) (t, θ) := fun t ht θ =>
    ((hW.contDiffAt (hstrip.mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp)).hasFDerivAt
  have hνa : ∀ t ∈ S.J, ∀ θ, HasFDerivAt ν (fderiv ℝ ν (t, θ)) (t, θ) := fun t ht θ =>
    ((hν.contDiffAt (hstrip.mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp)).hasFDerivAt
  set X : ℝ → ℝ × ℝ → E3 := fun t u => lift (W (t, u.1)) (u.2 + ν (t, u.1)) with hX
  have hsmooth : ContDiffOn ℝ ∞ (Function.uncurry X) (S.J ×ˢ Set.univ) := by
    have hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ)) (S.J ×ˢ Set.univ) :=
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    have hmap : Set.MapsTo (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ)) (S.J ×ˢ Set.univ)
        S.strip := fun p hp => ⟨hp.1, trivial⟩
    have h1 := hW.comp hg hmap
    have h2 := hν.comp hg hmap
    have h3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2 + ν (p.1, p.2.1)) (S.J ×ˢ Set.univ) :=
      (contDiff_snd.comp contDiff_snd).contDiffOn.add h2
    exact contDiff_lift.comp_contDiffOn (h1.prodMk h3)
  -- partial derivatives of one chart
  have hpart : ∀ t ∈ S.J, ∀ u : ℝ × ℝ,
      HasFDerivAt (X t) (fderiv ℝ (X t) u) u ∧
      fderiv ℝ (X t) u (1, 0) = lift (fderiv ℝ W (t, u.1) (0, 1)) (u.2 + ν (t, u.1)) +
        fderiv ℝ ν (t, u.1) (0, 1) • cross north (X t u) ∧
      fderiv ℝ (X t) u (0, 1) = cross north (X t u) := by
    intro t ht u
    have hd : ContDiffAt ℝ ∞ (X t) u := by
      have := (hsmooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t, u) ∈ S.J ×ˢ Set.univ from ⟨ht, trivial⟩)))
      exact this.comp u (contDiffAt_const.prodMk contDiffAt_id)
    have hF := (hd.differentiableAt (by simp)).hasFDerivAt
    refine ⟨hF, ?_, ?_⟩
    · have c : HasDerivAt (fun s : ℝ => ((s, u.2) : ℝ × ℝ)) (1, 0) u.1 :=
        (hasDerivAt_id u.1).prodMk (hasDerivAt_const u.1 u.2)
      have cW : HasDerivAt (fun s : ℝ => ((t, s) : ℝ × ℝ)) (0, 1) u.1 :=
        (hasDerivAt_const u.1 t).prodMk (hasDerivAt_id u.1)
      have h1 := hF.comp_hasDerivAt u.1 c
      have h2 := hasDerivAt_lift2 ((hWa t ht u.1).comp_hasDerivAt u.1 cW)
        ((hasDerivAt_const u.1 u.2).add ((hνa t ht u.1).comp_hasDerivAt u.1 cW))
      rw [zero_add] at h2
      exact h1.unique h2
    · have c : HasDerivAt (fun s : ℝ => ((u.1, s) : ℝ × ℝ)) (0, 1) u.2 :=
        (hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id u.2)
      have h1 := hF.comp_hasDerivAt u.2 c
      have h2 := hasDerivAt_lift2 (hasDerivAt_const u.2 (W (t, u.1)))
        ((hasDerivAt_id u.2).add_const (ν (t, u.1)))
      have e : lift 0 (u.2 + ν (t, u.1)) = 0 := by apply ext3 <;> simp [lift]
      simp only [id, e, zero_add, one_smul] at h2
      exact h1.unique h2
  have hmemV : ∀ t ∈ S.J, ∀ u, X t u ∈ S.V ∧ S.Ψ (X t u) = t := by
    intro t ht u
    have hρ := hS.radius _ (hWD t ht u.1).1
    have hm : merid (X t u) = W (t, u.1) := merid_lift hρ.le _
    exact ⟨by show merid (X t u) ∈ S.D; rw [hm]; exact (hWD t ht u.1).1,
      by show S.ψ (merid (X t u)) = t; rw [hm]; exact (hWD t ht u.1).2⟩
  have hνper : ∀ t ∈ S.J, ∀ θ θ', SameAngle θ θ' → ν (t, θ) = ν (t, θ') := by
    rintro t ht θ θ' ⟨k, hk⟩
    have hper : Function.Periodic (fun θ => ν (t, θ)) (2 * Real.pi) := (hprop t ht).2.2.1
    rw [show θ = θ' + k * (2 * Real.pi) by linarith]
    exact hper.int_mul k θ'
  refine ⟨X, ⟨hsmooth, fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨hrange, hfib, -, himm, b, c, hbc⟩ := hprop t ht
    refine
      { contDiff := ?_
        range_eq := ?_
        fibers := ?_
        immersion := ?_
        coefficients := ⟨b, S.A t, c, 1, fun u => ?_, fun u => ?_⟩ }
    · rw [contDiff_iff_contDiffAt]
      intro u
      have := (hsmooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t, u) ∈ S.J ×ˢ Set.univ from ⟨ht, trivial⟩)))
      exact (this.comp u (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
    · rw [hS.leaf_eq ht]
      ext x
      constructor
      · rintro ⟨⟨θ, ζ⟩, rfl⟩
        obtain ⟨m, hm⟩ : W (t, θ) ∈ Set.range (fun m => S.Y (t, m)) := by
          rw [← hrange]; exact ⟨θ, rfl⟩
        refine ⟨(m, ζ + ν (t, θ)), ?_⟩
        show lift (S.Y (t, m)) (ζ + ν (t, θ)) = lift (W (t, θ)) (ζ + ν (t, θ))
        simp only at hm
        rw [hm]
      · rintro ⟨⟨m, φ⟩, rfl⟩
        obtain ⟨θ, hθ⟩ : S.Y (t, m) ∈ Set.range (fun θ => W (t, θ)) := by
          rw [hrange]; exact ⟨m, rfl⟩
        refine ⟨(θ, φ - ν (t, θ)), ?_⟩
        show lift (W (t, θ)) (φ - ν (t, θ) + ν (t, θ)) = lift (S.Y (t, m)) φ
        simp only at hθ
        rw [hθ, sub_add_cancel]
    · intro u v
      obtain ⟨θ, ζ⟩ := u
      obtain ⟨θ', ζ'⟩ := v
      simp only
      constructor
      · intro h
        have hW' : W (t, θ) = W (t, θ') := by
          have := congrArg merid h
          rwa [merid_lift (hS.radius _ (hWD t ht θ).1).le,
            merid_lift (hS.radius _ (hWD t ht θ').1).le] at this
        have hθ := (hfib θ θ').1 hW'
        refine ⟨hθ, ?_⟩
        have hνe := hνper t ht θ θ' hθ
        have hρ := hS.radius _ (hWD t ht θ').1
        have h0 := congrArg (fun x : E3 => x 0) h
        have h1 := congrArg (fun x : E3 => x 1) h
        simp only [hX, lift, vec3_apply0, vec3_apply1, fin3_apply0, fin3_apply1, hW', hνe] at h0 h1
        exact sameAngle_add_right.mp
          (sameAngle_of_cos_sin (mul_left_cancel₀ hρ.ne' h0) (mul_left_cancel₀ hρ.ne' h1))
      · rintro ⟨hθ, hζ⟩
        have hW' := (hfib θ θ').2 hθ
        have hνe := hνper t ht θ θ' hθ
        have hs := sameAngle_add_right (c := ν (t, θ')) |>.mpr hζ
        show lift (W (t, θ)) (ζ + ν (t, θ)) = lift (W (t, θ')) (ζ' + ν (t, θ'))
        rw [hW', hνe]
        simp only [lift, cos_eq_of_sameAngle hs, sin_eq_of_sameAngle hs]
    · intro u
      obtain ⟨_, h1, h2⟩ := hpart t ht u
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hw
      have hw' : a • fderiv ℝ (X t) u (1, 0) + b • fderiv ℝ (X t) u (0, 1) = 0 := by
        rw [← map_smul, ← map_smul, ← map_add, ← hw]
        congr 1
        ext <;> simp
      rw [h1, h2] at hw'
      have hρ := hS.radius _ (hWD t ht u.1).1
      set w := fderiv ℝ W (t, u.1) (0, 1) with hwdef
      set φ := u.2 + ν (t, u.1)
      set ρ := (W (t, u.1)).1
      have hXu : X t u = lift (W (t, u.1)) φ := rfl
      rw [hXu, cross_north_lift] at hw'
      have e0 := congrArg (fun x : E3 => x 0) hw'
      have e1 := congrArg (fun x : E3 => x 1) hw'
      have e2 := congrArg (fun x : E3 => x 2) hw'
      simp only [lift, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vec3_apply0, vec3_apply1,
        vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2, smul_eq_mul] at e0 e1 e2
      have hsc := Real.sin_sq_add_cos_sq φ
      have ha1 : a * w.1 = 0 := by
        linear_combination Real.cos φ * e0 + Real.sin φ * e1 - a * w.1 * hsc
      have ha2 : a * w.2 = 0 := by linear_combination e2
      have ha : a = 0 := by
        by_contra hne
        apply himm u.1
        rw [← hwdef]
        ext
        · exact (mul_eq_zero.mp ha1).resolve_left hne
        · exact (mul_eq_zero.mp ha2).resolve_left hne
      subst ha
      have hb : b * ρ = 0 := by
        linear_combination (-Real.sin φ) * e0 + Real.cos φ * e1 - b * ρ * hsc
      have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_right hρ.ne'
      simp [hb0]
    · -- the θ row
      obtain ⟨_, h1, _⟩ := hpart t ht u
      obtain ⟨hxV, hΨ⟩ := hmemV t ht u
      have hy := (hWD t ht u.1).1
      have hψy := (hWD t ht u.1).2
      have hXu : X t u = lift (W (t, u.1)) (u.2 + ν (t, u.1)) := rfl
      have hK : cross north (X t u) = rotationField 0 north (X t u) := (rotationField_north _).symm
      have hpair := hS.pairing_B hxV
      have hprim := hS.primitive.gradient_eq _ hxV
      have hG := (hS.gradient_props hxV).1
      have hm : merid (X t u) = W (t, u.1) := merid_lift (hS.radius _ hy).le _
      obtain ⟨hb, hc⟩ := hbc u.1
      refine ⟨?_, ?_⟩
      · show inner ℝ (S.B (X t u)) (fderiv ℝ (X t) u (1, 0)) = b
        rw [h1, inner_add_right, real_inner_smul_right, hK]
        change _ + _ * angularPairing S.B (rotationField 0 north) (X t u) = b
        rw [hpair, hΨ, hXu, hS.inner_B_lift hy]
        exact hb
      · show inner ℝ (gradient S.Ψ (X t u)) (cross (S.B (X t u)) (fderiv ℝ (X t) u (1, 0))) /
          ‖gradient S.Ψ (X t u)‖ ^ 2 = c
        rw [h1, cross_add_right, cross_smul_right, inner_add_right, real_inner_smul_right, hK,
          ← hprim, real_inner_self_eq_norm_sq, hG, hm, hXu, hS.inner_grad_cross_lift hy, hψy]
        rw [← hc]
    · -- the ζ row
      obtain ⟨_, _, h2⟩ := hpart t ht u
      obtain ⟨hxV, hΨ⟩ := hmemV t ht u
      have hK : cross north (X t u) = rotationField 0 north (X t u) := (rotationField_north _).symm
      have hpair := hS.pairing_B hxV
      have hprim := hS.primitive.gradient_eq _ hxV
      refine ⟨?_, ?_⟩
      · show inner ℝ (S.B (X t u)) (fderiv ℝ (X t) u (0, 1)) = S.A t
        rw [h2, hK]
        change angularPairing S.B (rotationField 0 north) (X t u) = S.A t
        rw [hpair, hΨ]
      · show inner ℝ (gradient S.Ψ (X t u)) (cross (S.B (X t u)) (fderiv ℝ (X t) u (0, 1))) /
          ‖gradient S.Ψ (X t u)‖ ^ 2 = 1
        rw [h2, hK, ← hprim, real_inner_self_eq_norm_sq]
        exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hS.gradient_ne hxV)))
  · -- the rotation translates the second angle
    have hk : (1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by simp
    simp only [HasAngularOrbit, hk]
    intro u
    refine ⟨?_, fun v => ?_⟩
    · rw [(hpart t ht u).2.2, rotationField_north]
    · show rotatePoint 0 north v (lift (W (t, u.1)) (u.2 + ν (t, u.1))) =
        lift (W (t, (u + v • ((0 : ℝ), (1 : ℝ))).1)) ((u + v • ((0 : ℝ), (1 : ℝ))).2 +
          ν (t, (u + v • ((0 : ℝ), (1 : ℝ))).1))
      rw [lift_rot]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
        add_zero, mul_one]
      congr 1
      ring

end QS.UnitShell
