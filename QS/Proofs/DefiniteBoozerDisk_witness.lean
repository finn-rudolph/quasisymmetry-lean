module

public import QS.Statements.DefiniteBoozerDisk_witness
import QS.Proofs.RotationExampleCore
import QS.Proofs.CoreExampleRanks
import QS.Proofs.ZeroCircleCore
import QS.Proofs.PrimitiveRanks
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The two signs in `DefiniteBoozerDisk`. Reflect the varying solution of `AngularRigidity`
across the equatorial plane. The rotation is unchanged. The action primitive and the second
Boozer row change sign. -/

namespace QS.DefiniteBoozerDiskWitness

open FillingExample RotationExample

noncomputable section

private def reflected : E3 → E3 := (2 : ℝ) • resonant - varying

private def mirror : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap {
  toFun := fun x => !₂[x 0, x 1, -x 2]
  map_add' := by intros; apply ext3 <;> simp; ring
  map_smul' := by intros; apply ext3 <;> simp }

private theorem mirror_apply (x : E3) : mirror x = !₂[x 0, x 1, -x 2] := rfl

private theorem mirror_involutive : Function.Involutive mirror := by
  intro x
  apply ext3 <;> simp [mirror_apply]

private theorem mirror_inner (x y : E3) : inner ℝ (mirror x) (mirror y) = inner ℝ x y := by
  simp [inner_eq3, mirror_apply]

private theorem mirror_norm (x : E3) : ‖mirror x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, mirror_inner]

private theorem mirror_cross (x y : E3) :
    cross (mirror x) (mirror y) = -mirror (cross x y) := by
  apply ext3 <;> simp [mirror_apply, cross_apply0, cross_apply1, cross_apply2] <;> ring

private theorem reflected_mirror (x : E3) : reflected (mirror x) = mirror (varying x) := by
  apply ext3 <;> simp [reflected, mirror_apply, resonant, varying, q] <;> ring

private theorem gradient_mirror (x : E3) : gradient s (mirror x) = mirror (gradient s x) := by
  rw [gradient_s, gradient_s]
  apply ext3 <;> simp [mirror_apply, K, q]

private theorem mirror_leaf (t : ℝ) :
    mirror '' leaf (U \ Γ) s t = leaf (U \ Γ) s t := by
  have h : ∀ x ∈ leaf (U \ Γ) s t, mirror x ∈ leaf (U \ Γ) s t := by
    intro x hx
    simpa [leaf, U, Γ, s, q, mirror_apply] using hx
  exact Set.Subset.antisymm (Set.image_subset_iff.mpr h)
    (fun x hx => ⟨mirror x, h x hx, mirror_involutive x⟩)

/-! ### Reflect the chart, keeping its primitive phase and the rotation time. -/

private theorem mirror_deriv {X : ℝ × ℝ → E3} (hX : ContDiff ℝ 1 X) (u v : ℝ × ℝ) :
    fderiv ℝ (mirror ∘ X) u v = mirror (fderiv ℝ X u v) := by
  rw [(mirror.hasFDerivAt.comp u (hX.differentiable one_ne_zero u).hasFDerivAt).fderiv]
  rfl

private theorem mirror_coefficients {X : ℝ × ℝ → E3} (hX : ContDiff ℝ 1 X)
    {v : ℝ × ℝ} {b c : ℝ} (h : HasBoozerCoefficients varying s X v b c) :
    HasBoozerCoefficients reflected s (mirror ∘ X) v b (-c) := by
  intro u
  simp only [Function.comp_apply, mirror_deriv hX, reflected_mirror, gradient_mirror,
    mirror_cross, inner_neg_right, mirror_inner, mirror_norm, neg_div]
  exact ⟨(h u).1, congrArg Neg.neg (h u).2⟩

private theorem mirror_chart {t : ℝ} {X : ℝ × ℝ → E3}
    (h : IsJointChart (leaf (U \ Γ) s t) varying s X) :
    IsJointChart (leaf (U \ Γ) s t) reflected s (mirror ∘ X) where
  contDiff := mirror.contDiff.comp h.contDiff
  range_eq := by rw [Set.range_comp, h.range_eq, mirror_leaf]
  fibers u v := mirror_involutive.injective.eq_iff.trans (h.fibers u v)
  immersion u := by
    intro v w hvw
    rw [mirror_deriv h.contDiff, mirror_deriv h.contDiff] at hvw
    exact h.immersion u (mirror_involutive.injective hvw)
  coefficients := by
    obtain ⟨b, d, c, e, hθ, hφ⟩ := h.coefficients
    exact ⟨b, d, -c, -e, mirror_coefficients h.contDiff hθ, mirror_coefficients h.contDiff hφ⟩

private theorem mirror_orbit {X : ℝ × ℝ → E3} (hX : ContDiff ℝ 1 X) {M N : ℤ} {σ : ℝ}
    (h : HasAngularOrbit (rotatePoint 0 north) (cross north) X M N σ) :
    HasAngularOrbit (rotatePoint 0 north) (cross north) (mirror ∘ X) M N σ := by
  intro u
  constructor
  · rw [mirror_deriv hX, ← (h u).1, Function.comp_apply]
    apply ext3 <;> simp [cross_north_apply, mirror_apply]
  · intro v
    rw [Function.comp_apply, Function.comp_apply, ← (h u).2 v]
    apply ext3 <;> simp [mirror_apply, rotatePoint_apply0, rotatePoint_apply1, rotatePoint_apply2]

private theorem reflected_rep {t : ℝ} (ht : t ∈ I) :
    ∃ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ) (σ : ℝ),
      IsPrimitiveRepresentation (leaf (U \ Γ) s t) reflected s X M N b ∧ (σ = 1 ∨ σ = -1) ∧
        HasAngularOrbit (rotatePoint 0 north) (cross north) X M N σ := by
  obtain ⟨X, M, N, b, σ, ⟨h, hc, hp, hn, he⟩, hσ, ho⟩ := rep_varying ht
  refine ⟨mirror ∘ X, M, N, b, σ, ⟨mirror_chart h, hc, hp, hn, ?_⟩, hσ, mirror_orbit h.contDiff ho⟩
  intro u
  rw [Function.comp_apply, reflected_mirror, mirror_norm, he]

/-! ### The reflected field on the whole solid. -/

private theorem reflected_partial {x : E3} (hx : x ∈ U) (j i : Fin 3) :
    partialDeriv reflected x j i =
      2 * partialDeriv resonant x j i - partialDeriv varying x j i := by
  have hr := (contDiffOn_resonant.contDiffAt (isOpen_U.mem_nhds hx)).differentiableAt (by simp)
  have hv := (contDiffOn_varying.contDiffAt (isOpen_U.mem_nhds hx)).differentiableAt (by simp)
  rw [partialDeriv, reflected, fderiv_sub (hr.const_smul (2 : ℝ)) hv, fderiv_const_smul_field]
  rfl

private theorem reflected_div {x : E3} (hx : x ∈ U) : divergence reflected x = 0 := by
  have hr := divergence_resonant hx
  have hv := divergence_varying hx
  simp only [divergence_eq_sum3, reflected_partial hx] at hr hv ⊢
  linear_combination 2 * hr - hv

private theorem reflected_curl {x : E3} (hx : x ∈ U) :
    curl reflected x = (10 : ℝ) • cross north x := by
  have h : curl reflected x = (2 : ℝ) • curl resonant x - curl varying x := by
    apply ext3 <;>
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, curl_apply_zero, curl_apply_one,
        curl_apply_two, reflected_partial hx] <;> ring
  rw [h, curl_resonant hx, curl_varying hx, smul_zero, zero_sub, cross_north_apply]
  apply ext3 <;> simp

private theorem reflected_pairing {x : E3} (hx : x ∈ U) :
    angularPairing reflected (cross north) x = 1 := by
  have hq := q_ne_zero_of_mem_U hx
  have hr := pairing_resonant hq
  have hv := pairing_varying hq
  unfold angularPairing at hr hv ⊢
  rw [reflected, Pi.sub_apply, Pi.smul_apply, inner_sub_left, real_inner_smul_left, hr, hv]
  norm_num

private theorem reflected_primitive : IsActionPrimitive U reflected (cross north) s where
  smooth := (contDiff_s _).contDiffOn
  gradient_eq x hx := by
    rw [reflected, Pi.sub_apply, Pi.smul_apply, cross_sub_left, cross_smul_left,
      cross_resonant_north, smul_zero, zero_sub, cross_varying_north (q_ne_zero_of_mem_U hx),
      gradient_neg_s, gradient_s]
    apply ext3 <;> simp

private theorem reflected_equilibrium (p₀ : ℝ) : IsEquilibrium U reflected (pressure p₀) where
  isOpen := isOpen_U
  field_smooth :=
    ((contDiffOn_resonant.const_smul (2 : ℝ)).sub contDiffOn_varying).of_le le_top
  pressure_smooth := (isEquilibrium_varying p₀).pressure_smooth
  nonzero x hx := by
    intro h
    have hp := reflected_pairing hx
    simp [angularPairing, h] at hp
  solenoidal _ hx := reflected_div hx
  balance x hx := by
    rw [reflected_curl hx, cross_smul_left, cross_swap, ← reflected_primitive.gradient_eq x hx,
      gradient_s, gradient_pressure]
    apply ext3 <;> simp

private theorem reflected_axis {x : E3} (hx : x ∈ Γ) : reflected x = cross north x := by
  rw [reflected, Pi.sub_apply, Pi.smul_apply, resonant_on_Γ hx, varying_on_Γ hx, two_smul,
    add_sub_cancel_right]

private theorem reflected_label (p₀ : ℝ) : IsRegularLabel (U \ Γ) reflected (pressure p₀) s I :=
  { isRegularLabel_varying p₀ with
    tangent := fun x _ => by
      rw [reflected, Pi.sub_apply, Pi.smul_apply, inner_sub_left, real_inner_smul_left,
        resonant_tangent, varying_tangent, mul_zero, sub_zero] }

private theorem reflected_filling (p₀ : ℝ) : IsAngularFilling U Γ reflected (pressure p₀) s I where
  solid := isOpenSolidTorus_U
  equilibrium := reflected_equilibrium p₀
  axis := by
    obtain ⟨hΓ, γ, L, hγ, hr, hd⟩ := (isAngularFilling_varying p₀).axis
    refine ⟨hΓ, γ, L, hγ, hr, fun t => ?_⟩
    have hx : γ t ∈ Γ := hr ▸ Set.mem_range_self t
    rw [hd, varying_on_Γ hx, reflected_axis hx]
  label := reflected_label p₀
  enclosed := fun _ ht => enclosed ht
  shrinking := shrinking
  angular := fun _ ht => by
    obtain ⟨X, M, N, b, _, h, -⟩ := reflected_rep ht
    exact ⟨X, M, N, b, h⟩

/-! ### The rotation has pairing and speed both equal to one. -/

private theorem reflected_rot (v : ℝ) (x : E3) :
    reflected (rotatePoint 0 north v x) = rotateVector north v (reflected x) := by
  simp only [reflected, Pi.sub_apply, Pi.smul_apply, resonant_rot, varying_rot]
  simp only [rotateVector_eq_rotatePoint, ← rotCLM_apply, map_sub, map_smul]

private theorem reflected_decomposition {x : E3} (hx : x ∈ U) :
    strengthSq reflected x • cross north x =
      (1 : ℝ) • reflected x + (1 : ℝ) • cross (gradient s x) (reflected x) := by
  have h : inner ℝ (cross north x) (reflected x) = 1 := by
    rw [real_inner_comm]
    exact reflected_pairing hx
  rw [one_smul, one_smul, reflected_primitive.gradient_eq x hx, cross_cross_eq_left,
    real_inner_self_eq_norm_sq, h, one_smul, add_sub_cancel]
  rfl

private theorem reflected_extended :
    IsExtendedAngularAction U Γ reflected s I (rotatePoint 0 north) (cross north)
      s (fun _ => 1) (fun _ => 1) where
  regular := isRegularAngularAction_rot (p := pressure 0)
    ⟨isEquilibrium_mono (reflected_equilibrium 0) isOpen_UΓ Set.sdiff_subset, reflected_label 0⟩
    (fun _ _ hx => rot_mem_UΓ hx) (fun _ hx => q_ne_zero_of_mem_U hx.1)
    (fun x _ v => reflected_rot v x) (fun x _ v => s_rot v x) (fun _ ht => reflected_rep ht)
    contDiffOn_const contDiffOn_const (fun _ _ => Or.inl one_ne_zero)
    (actionPrimitive_mono reflected_primitive Set.sdiff_subset)
    ⟨id, contDiffOn_id, fun t _ => hasDerivAt_id t, fun _ _ => rfl⟩
    (fun _ hx => reflected_pairing hx.1) (fun x _ => (one_smul ℝ (gradient s x)).symm)
    (fun _ hx => reflected_decomposition hx.1)
  action := extended_varying.action
  primitive := reflected_primitive

private theorem reflected_core (p₀ : ℝ) :
    HasCoreData U Γ reflected (pressure p₀) s I (rotatePoint 0 north) (cross north)
      s (fun _ => 1) (fun _ => 1) 1 1 0 :=
  hasCoreData_rot reflected_extended (reflected_equilibrium p₀) (fun x _ v => reflected_rot v x)
    (fun _ hx => reflected_axis hx) p₀ (fun x hx => by simp [pressure, (s_eq_zero_iff x).2 hx])
    (fun _ hx => fderiv_eq_zero_of_gradient (gradient_pressure_on_Γ p₀ hx))
    (fun x hx => (s_eq_zero_iff x).2 hx)
    (fun x hx => fderiv_eq_zero_of_gradient (by rw [gradient_s]; simp [K, hx.1, hx.2]))

/-- Use the computed rank of -s at one point. The signed label in `PrimitiveRanks` gives σ a > 0
on a nonempty interval, which selects the required sign since a is identically ε. -/
private theorem signature {p₀ ε : ℝ} {B : E3 → E3} (hε : ε = 1 ∨ ε = -1)
    (hF : IsAngularFilling U Γ B (pressure p₀) s I)
    (hC : HasCoreData U Γ B (pressure p₀) s I (rotatePoint 0 north) (cross north)
      (ε • s) (fun _ => 1) (fun _ => ε) 1 1 0) :
    HasPrimitiveSignature Γ (cross north) (ε • s) 2 ε := by
  obtain ⟨-, -, d, σ, hS, -, hL⟩ := PrimitiveRanks.proof _ _ _ _ _ _ hF _ _ _ _ _ _ _ _ hC
  obtain ⟨-, γ, _, _, hr, -⟩ := hF.axis
  have hx : γ 0 ∈ Γ := hr ▸ Set.mem_range_self 0
  have he : -ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hΨ : ε • s = fun y => -ε * (-s) y + 0 := by funext y; simp
  have hd := (hS.rank _ hx).symm
  rw [hΨ, ZeroCircle.primitiveRank_affine he, CoreExample.primitiveRank_neg_s hx] at hd
  subst d
  obtain ⟨t, ht, _, _, _, _, _, _, hpos, -⟩ := hL (by decide)
  have h : 0 < σ * ε := hpos t ⟨ht, le_rfl⟩
  have hσε : σ = ε := by
    rcases hS.sign with rfl | rfl <;> rcases hε with rfl | rfl <;>
      first | rfl | norm_num at h
  rwa [hσε] at hS

end

end QS.DefiniteBoozerDiskWitness

open QS.FillingExample QS.RotationExample QS.DefiniteBoozerDiskWitness in
public theorem QS.DefiniteBoozerDisk_witness.proof : QS.DefiniteBoozerDisk_witness := by
  intro p₀ ε hε
  let B := if ε = -1 then varying else reflected
  have hF : QS.IsAngularFilling U Γ B (pressure p₀) s I := by
    unfold B
    split
    · exact isAngularFilling_varying p₀
    · exact reflected_filling p₀
  have hC : QS.HasCoreData U Γ B (pressure p₀) s I (QS.rotatePoint 0 north) (QS.cross north)
      (ε • s) (fun _ => 1) (fun _ => ε) 1 1 0 := by
    rcases hε with rfl | rfl
    · simpa [B, show (1 : ℝ) ≠ -1 by norm_num] using reflected_core p₀
    · simpa [B] using hasCoreData_varying p₀
  exact ⟨hF, hC, signature hε hF hC⟩
