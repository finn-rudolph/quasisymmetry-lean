module

public import QS.Proofs.JointBoozerChange
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A joint chart composed with an integral unimodular affine change of angles is a
joint chart of the same leaf, with rows `(b, c) ↦ (b, c) L` (`JointBoozerAtlas`, part 2, converse
direction). Used for the sheared charts of `QS.JointBoozerAtlas_witness`; reusable wherever a
marking is changed (`RegularAngularAction`, `CoreActionExtension`). -/

@[expose] public section

namespace QS.JointBoozer

open scoped ContDiff
open FillingExample (cross_add_right cross_smul_right)

theorem changeAngles_eq_aff (L : Matrix (Fin 2) (Fin 2) ℤ) (d : ℝ × ℝ) :
    changeAngles L d = affAngles (L 0 0) (L 0 1) (L 1 0) (L 1 1) d := rfl

theorem contDiff_affAngles (a00 a01 a10 a11 : ℝ) (d : ℝ × ℝ) :
    ContDiff ℝ ∞ (affAngles a00 a01 a10 a11 d) := by
  have : affAngles a00 a01 a10 a11 d = fun u => linAngles a00 a01 a10 a11 u + d := by
    funext u; ext <;> simp [affAngles, linAngles_apply]
  rw [this]
  exact (linAngles a00 a01 a10 a11).contDiff.add contDiff_const

/-- The two Boozer values on an arbitrary partial of a chart with constant rows. -/
theorem boozer_apply {B : E3 → E3} {s : E3 → ℝ} {X : ℝ × ℝ → E3} {bθ bφ cθ cφ : ℝ}
    (h1 : HasBoozerCoefficients B s X (1, 0) bθ cθ) (h2 : HasBoozerCoefficients B s X (0, 1) bφ cφ)
    (u v : ℝ × ℝ) :
    inner ℝ (B (X u)) (fderiv ℝ X u v) = bθ * v.1 + bφ * v.2 ∧
      cForm B s (X u) (fderiv ℝ X u v) = cθ * v.1 + cφ * v.2 := by
  obtain ⟨hb1, hc1⟩ := h1 u
  obtain ⟨hb2, hc2⟩ := h2 u
  have hL : fderiv ℝ X u v = v.1 • fderiv ℝ X u (1, 0) + v.2 • fderiv ℝ X u (0, 1) := by
    conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by
      ext <;> simp]
    rw [map_add, map_smul, map_smul]
  constructor
  · rw [hL, inner_add_right, inner_smul_right, inner_smul_right, hb1, hb2]; ring
  · unfold cForm
    rw [hL, cross_add_right, cross_smul_right, cross_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, add_div, mul_div_assoc, mul_div_assoc, hc1, hc2]
    ring

section Compose

variable {S : Set E3} {B : E3 → E3} {s : E3 → ℝ} {X : ℝ × ℝ → E3}

private theorem det_facts {L : Matrix (Fin 2) (Fin 2) ℤ} (hL : IsUnit L.det) :
    ((L 0 0 : ℝ) * L 1 1 - L 0 1 * L 1 0) = L.det ∧ (L.det : ℝ) * L.det = 1 := by
  refine ⟨by rw [Matrix.det_fin_two]; push_cast; ring, ?_⟩
  rcases Int.isUnit_iff.1 hL with h | h <;> rw [h] <;> norm_num

theorem changeAngles_surjective {L : Matrix (Fin 2) (Fin 2) ℤ} (hL : IsUnit L.det) (d : ℝ × ℝ) :
    Function.Surjective (changeAngles L d) := by
  obtain ⟨hdet, he⟩ := det_facts hL
  intro w
  refine ⟨((L.det : ℝ) * (L 1 1 * (w.1 - d.1) - L 0 1 * (w.2 - d.2)),
    (L.det : ℝ) * (L 0 0 * (w.2 - d.2) - L 1 0 * (w.1 - d.1))), ?_⟩
  simp only [changeAngles]
  ext
  · simp only
    linear_combination (w.1 - d.1) * he + (L.det : ℝ) * (w.1 - d.1) * hdet
  · simp only
    linear_combination (w.2 - d.2) * he + (L.det : ℝ) * (w.2 - d.2) * hdet

theorem sameAngle_changeAngles {L : Matrix (Fin 2) (Fin 2) ℤ} (hL : IsUnit L.det) (d u v : ℝ × ℝ) :
    (SameAngle (changeAngles L d u).1 (changeAngles L d v).1 ∧
      SameAngle (changeAngles L d u).2 (changeAngles L d v).2) ↔
      (SameAngle u.1 v.1 ∧ SameAngle u.2 v.2) := by
  obtain ⟨hdet, he⟩ := det_facts hL
  simp only [changeAngles]
  constructor
  · rintro ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩
    refine ⟨⟨L.det * (L 1 1 * k1 - L 0 1 * k2), ?_⟩, ⟨L.det * (L 0 0 * k2 - L 1 0 * k1), ?_⟩⟩
    · simp only [Int.cast_mul, Int.cast_sub]
      linear_combination ((L.det : ℝ) * L 1 1) * h1 - ((L.det : ℝ) * L 0 1) * h2 -
        (u.1 - v.1) * he - (L.det : ℝ) * (u.1 - v.1) * hdet
    · simp only [Int.cast_mul, Int.cast_sub]
      linear_combination (-((L.det : ℝ) * L 1 0)) * h1 + ((L.det : ℝ) * L 0 0) * h2 -
        (u.2 - v.2) * he - (L.det : ℝ) * (u.2 - v.2) * hdet
  · rintro ⟨⟨j1, h1⟩, ⟨j2, h2⟩⟩
    refine ⟨⟨L 0 0 * j1 + L 0 1 * j2, ?_⟩, ⟨L 1 0 * j1 + L 1 1 * j2, ?_⟩⟩
    · simp only [Int.cast_mul, Int.cast_add]
      linear_combination (L 0 0 : ℝ) * h1 + (L 0 1 : ℝ) * h2
    · simp only [Int.cast_mul, Int.cast_add]
      linear_combination (L 1 0 : ℝ) * h1 + (L 1 1 : ℝ) * h2

theorem fderiv_comp_changeAngles (hX : Differentiable ℝ X) (L : Matrix (Fin 2) (Fin 2) ℤ)
    (d u v : ℝ × ℝ) :
    fderiv ℝ (fun u => X (changeAngles L d u)) u v =
      fderiv ℝ X (changeAngles L d u) ((L 0 0 : ℝ) * v.1 + L 0 1 * v.2, L 1 0 * v.1 + L 1 1 * v.2) := by
  have h := ((hX _).hasFDerivAt.comp u
    (hasFDerivAt_affAngles (L 0 0) (L 0 1) (L 1 0) (L 1 1) d u)).fderiv
  have e : (fun u => X (changeAngles L d u)) = X ∘ affAngles (L 0 0) (L 0 1) (L 1 0) (L 1 1) d :=
    rfl
  rw [e, h]
  simp [linAngles_apply, changeAngles_eq_aff]

/-- A joint chart composed with an integral unimodular affine change of angles is a joint
chart of the same level. -/
theorem isJointChart_changeAngles (hX : IsJointChart S B s X) {L : Matrix (Fin 2) (Fin 2) ℤ}
    (hL : IsUnit L.det) (d : ℝ × ℝ) : IsJointChart S B s (fun u => X (changeAngles L d u)) := by
  obtain ⟨hdet, he⟩ := det_facts hL
  have hXd : Differentiable ℝ X := hX.contDiff.differentiable one_ne_zero
  obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := hX.coefficients
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [changeAngles_eq_aff]
    exact hX.contDiff.comp ((contDiff_affAngles _ _ _ _ d).of_le (WithTop.coe_le_coe.2 le_top))
  · rw [← hX.range_eq]
    exact (changeAngles_surjective hL d).range_comp X
  · intro u v
    rw [hX.fibers]
    exact sameAngle_changeAngles hL d u v
  · intro u
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [fderiv_comp_changeAngles hXd] at hv
    have h0 := (hX.immersion (changeAngles L d u)) (hv.trans (map_zero _).symm)
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
    obtain ⟨e1, e2⟩ := h0
    have z1 : v.1 = 0 := by
      linear_combination ((L.det : ℝ) * L 1 1) * e1 - ((L.det : ℝ) * L 0 1) * e2 - v.1 * he -
        (L.det : ℝ) * v.1 * hdet
    have z2 : v.2 = 0 := by
      linear_combination (-((L.det : ℝ) * L 1 0)) * e1 + ((L.det : ℝ) * L 0 0) * e2 - v.2 * he -
        (L.det : ℝ) * v.2 * hdet
    ext <;> simp [z1, z2]
  · refine ⟨bθ * L 0 0 + bφ * L 1 0, bθ * L 0 1 + bφ * L 1 1, cθ * L 0 0 + cφ * L 1 0,
      cθ * L 0 1 + cφ * L 1 1, fun u => ?_, fun u => ?_⟩
    · obtain ⟨eb, ec⟩ := boozer_apply h1 h2 (changeAngles L d u)
        ((L 0 0 : ℝ) * 1 + L 0 1 * 0, L 1 0 * 1 + L 1 1 * 0)
      refine ⟨?_, ?_⟩
      · show inner ℝ (B (X (changeAngles L d u)))
          (fderiv ℝ (fun u => X (changeAngles L d u)) u (1, 0)) = _
        rw [fderiv_comp_changeAngles hXd, eb]; simp
      · show cForm B s (X (changeAngles L d u))
          (fderiv ℝ (fun u => X (changeAngles L d u)) u (1, 0)) = _
        rw [fderiv_comp_changeAngles hXd, ec]; simp
    · obtain ⟨eb, ec⟩ := boozer_apply h1 h2 (changeAngles L d u)
        ((L 0 0 : ℝ) * 0 + L 0 1 * 1, L 1 0 * 0 + L 1 1 * 1)
      refine ⟨?_, ?_⟩
      · show inner ℝ (B (X (changeAngles L d u)))
          (fderiv ℝ (fun u => X (changeAngles L d u)) u (0, 1)) = _
        rw [fderiv_comp_changeAngles hXd, eb]; simp
      · show cForm B s (X (changeAngles L d u))
          (fderiv ℝ (fun u => X (changeAngles L d u)) u (0, 1)) = _
        rw [fderiv_comp_changeAngles hXd, ec]; simp

end Compose

end QS.JointBoozer
