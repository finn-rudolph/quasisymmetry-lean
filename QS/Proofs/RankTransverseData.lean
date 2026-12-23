module

public import QS.Defs.RankOneSources
public import QS.Proofs.RankTransverseLaw
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Scalar facts on V data (`statements/TransverseKernelRigidity.md`): smoothness of `K = k²`,
continuity and sign of the state norm `G = p² + T²`, and the open zero-norm arcs. On such an
arc `p = T = 0`, the tilt law gives `D(K s² + 1/K) = 0`, hence `(DK)² = 4CK − 4` with a
constant `C`. No row enters here. -/

public section

namespace QS.RankTransverse

open Set RankOne
open scoped ContDiff

variable {d : Data}

theorem k_contDiff (hreg : d.RegularOn univ) : ContDiff ℝ ∞ d.k :=
  contDiffOn_univ.mp hreg.curvature

theorem τ_contDiff (hreg : d.RegularOn univ) : ContDiff ℝ ∞ d.τ :=
  contDiffOn_univ.mp hreg.torsion

theorem s_contDiff (hreg : d.RegularOn univ) : ContDiff ℝ ∞ d.s :=
  contDiffOn_univ.mp hreg.tilt

theorem K_eq (d : Data) : d.K = fun l => d.k l ^ 2 := rfl

theorem K_contDiff (hreg : d.RegularOn univ) : ContDiff ℝ ∞ d.K := by
  rw [K_eq]; exact (k_contDiff hreg).pow 2

theorem K_pos (hreg : d.RegularOn univ) (l : ℝ) : 0 < d.K l := by
  have := hreg.positive l trivial
  show 0 < d.k l ^ 2
  positivity

theorem K_periodic {L : ℝ} (hper : d.HasPeriod L) : Function.Periodic d.K L := fun l => by
  simp only [K_eq, hper.curvature l]

theorem hasDerivAt_K (hreg : d.RegularOn univ) (l : ℝ) :
    HasDerivAt d.K (2 * d.k l * deriv d.k l) l := by
  have hk := ((k_contDiff hreg).differentiable (by simp) l).hasDerivAt
  rw [K_eq]
  convert hk.pow 2 using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]

theorem G_eq (d : Data) : d.G = fun l =>
    (deriv d.k l / d.k l + -d.c.b * d.s l) ^ 2 + (d.τ l - d.c.I + d.c.b / d.k l ^ 2) ^ 2 := rfl

theorem G_continuous (hreg : d.RegularOn univ) : Continuous d.G := by
  have hk := k_contDiff hreg
  have hdk : Continuous (deriv d.k) := hk.continuous_deriv (by simp)
  have hk0 : ∀ l, d.k l ≠ 0 := fun l => (hreg.positive l trivial).ne'
  have hK0 : ∀ l, d.k l ^ 2 ≠ 0 := fun l => pow_ne_zero 2 (hk0 l)
  rw [G_eq]
  exact ((hdk.div hk.continuous hk0).add (continuous_const.mul (s_contDiff hreg).continuous)).pow 2
    |>.add ((((τ_contDiff hreg).continuous.sub continuous_const).add
      (continuous_const.div (hk.continuous.pow 2) hK0)).pow 2)

theorem G_nonneg (d : Data) (l : ℝ) : 0 ≤ d.G l := by
  show 0 ≤ d.pD l ^ 2 + d.T l ^ 2
  positivity

theorem pD_T_of_G (d : Data) {l : ℝ} (h : d.G l = 0) : d.pD l = 0 ∧ d.T l = 0 := by
  have h' : d.pD l ^ 2 + d.T l ^ 2 = 0 := h
  have h1 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h'
  exact ⟨pow_eq_zero_iff two_ne_zero |>.mp h1.1, pow_eq_zero_iff two_ne_zero |>.mp h1.2⟩

/-- An open arc of zero state norm has the affine law `(DK)² = 4CK − 4`, from the tilt law alone. -/
theorem zero_law (hV : d.c.InV) (hreg : d.RegularOn univ) {a b : ℝ}
    (hric : d.RiccatiOn (Ioo a b)) (hG : ∀ l ∈ Ioo a b, d.G l = 0) :
    ∃ F : ℝ → ℝ, CubicLaw F ∧ ∀ l ∈ Ioo a b, deriv d.K l ^ 2 = F (d.K l) := by
  obtain ⟨hh, hb, -⟩ := hV
  rcases (Ioo a b).eq_empty_or_nonempty with he | ⟨m, hm⟩
  · exact ⟨fun _ => 0, Or.inl ⟨0, 0, fun x => by simp⟩, by simp [he]⟩
  have hk := k_contDiff hreg
  have hs := s_contDiff hreg
  set φ : ℝ → ℝ := fun l => d.K l * d.s l ^ 2 + (d.K l)⁻¹ with hφ
  -- the two vanishing components and the tilt law at a point of the arc
  have hloc : ∀ l ∈ Ioo a b, deriv d.k l = d.k l * d.s l ∧
      deriv d.s l = -d.s l ^ 2 + ((d.K l)⁻¹) ^ 2 := by
    intro l hl
    obtain ⟨hp, hT⟩ := pD_T_of_G d (hG l hl)
    have hk0 : d.k l ≠ 0 := (hreg.positive l trivial).ne'
    have hK0 : d.K l ≠ 0 := (K_pos hreg l).ne'
    have hp' : deriv d.k l / d.k l + -d.c.b * d.s l = 0 := hp
    have hT' : d.τ l - d.c.I + d.c.b / d.K l = 0 := hT
    rw [hb] at hp' hT'
    have hr := hric l hl
    rw [hh, hb] at hr
    constructor
    · field_simp at hp'
      linarith
    · have ht : d.τ l - d.c.I = -1 / d.K l := by
        field_simp at hT' ⊢
        linarith
      rw [hr, ht]
      field_simp
      ring
  have hφd : ∀ l ∈ Ioo a b, HasDerivAt φ 0 l := by
    intro l hl
    obtain ⟨hdk, hds⟩ := hloc l hl
    have hK0 : d.K l ≠ 0 := (K_pos hreg l).ne'
    have h1 := hasDerivAt_K hreg l
    have h2 := (hs.differentiable (by simp) l).hasDerivAt
    have h3 := (h1.mul (h2.pow 2)).add (h1.inv hK0)
    convert h3 using 1
    rw [hdk, hds]
    have hKk : d.K l = d.k l ^ 2 := rfl
    have hk0 : d.k l ≠ 0 := (hreg.positive l trivial).ne'
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    rw [hKk]
    field_simp
    ring
  have hconst : ∀ l ∈ Ioo a b, φ l = φ m := fun l hl =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun l hl => (hφd l hl).differentiableAt.differentiableWithinAt)
      (fun l hl => (hφd l hl).deriv) hl hm
  refine ⟨fun x => 4 * φ m * x + -4, Or.inl ⟨4 * φ m, -4, fun x => rfl⟩, fun l hl => ?_⟩
  obtain ⟨hdk, -⟩ := hloc l hl
  have hK0 : d.K l ≠ 0 := (K_pos hreg l).ne'
  rw [(hasDerivAt_K hreg l).deriv, hdk, ← hconst l hl]
  have hKk : d.K l = d.k l ^ 2 := rfl
  have hk0 : d.k l ≠ 0 := (hreg.positive l trivial).ne'
  simp only [hφ]
  rw [hKk]
  field_simp
  ring

end QS.RankTransverse
