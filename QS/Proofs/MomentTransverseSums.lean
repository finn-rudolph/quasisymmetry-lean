module

public import QS.Proofs.MomentTransverseOmega
public import QS.Proofs.MomentTransverseSecond
public import QS.Proofs.MomentTransverseNormal
import QS.Lib.Vector3
import QS.Proofs.ZeroMomentTraceCalculus
import QS.Proofs.ZeroMomentTraceField
import QS.Proofs.ZeroMomentFrenet
import QS.Proofs.ZeroMomentFrame
import QS.Proofs.ZeroMomentBracket
import QS.Proofs.AngularDefectCurrent
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The transverse derivatives of `Φ = tr (DB)² + Σ_u |DB u|²` and `Φ₃ = Σ_u ⟨DB DB u, DB u⟩`
on the core.

* `frame_sums_deriv`: for `M` with the matrix of `DB` on the core and any `D`, the two frame sums
  of `fderiv_sqFrame_apply` and `fderiv_cubeFrame_apply` as polynomials in the entries of `D`.
* `sqFrame_frame_eq`, `cubeFrame_frame_eq`: `Φ` and `Φ₃` do not depend on the frame.
* With the second-order frame (`second_frame_tangent`, `second_frame_normal`), at `η l`, for
  `V = kL` and `W = N/k`, with `w = k²`, `x, x', x''`, `τ, τ', τ''`:
  - `fderiv_sqFrame_V`: `dΦ(V) = -4(4wτx + 2wτ' + 2λ²τ' - 10λττ' - 2λxx' + λx'' + 12τ²τ' +
    8τxx' - 2τx'' + 4τ'x² + 2τ''x)`;
  - `fderiv_cubeFrame_V`: `dΦ₃(V) = 3w(4τx² + 2τx' + 4τ'x + τ'') = 3(wτ)''`;
  - `fderiv_sqFrame_W`: `dΦ(W)` with `dλ(W)`;
  - `fderiv_cubeFrame_W`: `dΦ₃(W) = -3(6wx - 2λτx - 3λτ' + 4τ²x + 8ττ' + 2xx' - x'')`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

/-- The two frame sums of `dΦ(v)` and `dΦ₃(v)` for `M = DB` with the core matrix and any `D`. -/
theorem frame_sums_deriv (M D : E3 →L[ℝ] E3) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) {k x τ c : ℝ} (hT : M t = k • n)
    (hN : M n = k • t + (-x) • n + c • cross t n)
    (hL : M (cross t n) = (-τ) • n + x • cross t n)
    {a1 a2 a3 b1 b2 b3 d1 d2 d3 : ℝ} (hDt : D t = a1 • t + a2 • n + a3 • cross t n)
    (hDn : D n = b1 • t + b2 • n + b3 • cross t n)
    (hDl : D (cross t n) = d1 • t + d2 • n + d3 • cross t n) :
    (inner ℝ (D (M t)) t + inner ℝ (D (M n)) n + inner ℝ (D (M (cross t n))) (cross t n)) +
        (inner ℝ (M (D t)) t + inner ℝ (M (D n)) n + inner ℝ (M (D (cross t n))) (cross t n)) +
        2 * (inner ℝ (D t) (M t) + inner ℝ (D n) (M n) +
          inner ℝ (D (cross t n)) (M (cross t n))) =
      4 * a2 * k + 4 * b1 * k - 4 * b2 * x + 2 * b3 * c - 2 * b3 * τ + 2 * c * d2 -
        2 * d2 * τ + 4 * d3 * x ∧
    (inner ℝ (D (M t)) (M t) + inner ℝ (M (D t)) (M t) + inner ℝ (M (M t)) (D t)) +
        (inner ℝ (D (M n)) (M n) + inner ℝ (M (D n)) (M n) + inner ℝ (M (M n)) (D n)) +
        (inner ℝ (D (M (cross t n))) (M (cross t n)) +
          inner ℝ (M (D (cross t n))) (M (cross t n)) +
          inner ℝ (M (M (cross t n))) (D (cross t n))) =
      3 * a1 * k ^ 2 - 3 * a2 * k * x + 2 * a3 * c * k - a3 * k * τ - 3 * b1 * k * x +
        b2 * c ^ 2 - b2 * c * τ + 3 * b2 * k ^ 2 + b2 * τ ^ 2 + 3 * b2 * x ^ 2 + c ^ 2 * d3 +
        c * d1 * k - c * d3 * τ - 2 * d1 * k * τ + d3 * τ ^ 2 + 3 * d3 * x ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := frame_table ht hn htn
  constructor
  · simp only [hT, hN, hL, hDt, hDn, hDl, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    ring
  · simp only [hT, hN, hL, hDt, hDn, hDl, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    ring

/-- `Σ_u ⟨M M u, M u⟩ = tr (M* M M)` in any frame. -/
theorem cube_frame (M : E3 →L[ℝ] E3) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) :
    inner ℝ (M (M t)) (M t) + inner ℝ (M (M n)) (M n) +
        inner ℝ (M (M (cross t n))) (M (cross t n)) =
      traceCLM ((ContinuousLinearMap.adjoint M).comp (M.comp M)) := by
  rw [traceCLM_frame ht hn htn]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

theorem sqFrame_frame_eq (B : E3 → E3) {t n t' n' : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) (ht' : ‖t'‖ = 1) (hn' : ‖n'‖ = 1) (htn' : inner ℝ t' n' = 0) :
    sqFrame B t n = sqFrame B t' n' := by
  funext z
  unfold sqFrame frobFrame
  rw [frobenius_frame_eq (fderiv ℝ B z) ht hn htn ht' hn' htn']

theorem cubeFrame_frame_eq (B : E3 → E3) {t n t' n' : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) (ht' : ‖t'‖ = 1) (hn' : ‖n'‖ = 1) (htn' : inner ℝ t' n' = 0) :
    cubeFrame B t n = cubeFrame B t' n' := by
  funext z
  unfold cubeFrame
  rw [cube_frame (fderiv ℝ B z) ht hn htn, cube_frame (fderiv ℝ B z) ht' hn' htn']

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

section Core

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
  (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
include H hη hlam

omit hlam in
/-- `dΦ(v)` and `dΦ₃(v)` at `η l` as frame sums in the Frenet frame of `η` at `l`, for any
frame `(t, n)` of the definition. -/
theorem frame_sums_deriv_param (l : ℝ) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) (v : E3) :
    fderiv ℝ (sqFrame B t n) (η l) v =
      (inner ℝ (fderiv ℝ (fderiv ℝ B) (η l) v (fderiv ℝ B (η l) (deriv η l))) (deriv η l) +
        inner ℝ (fderiv ℝ (fderiv ℝ B) (η l) v (fderiv ℝ B (η l) (Frenet.normal η l)))
          (Frenet.normal η l) +
        inner ℝ (fderiv ℝ (fderiv ℝ B) (η l) v (fderiv ℝ B (η l) (Frenet.binormal η l)))
          (Frenet.binormal η l)) +
      (inner ℝ (fderiv ℝ B (η l) (fderiv ℝ (fderiv ℝ B) (η l) v (deriv η l))) (deriv η l) +
        inner ℝ (fderiv ℝ B (η l) (fderiv ℝ (fderiv ℝ B) (η l) v (Frenet.normal η l)))
          (Frenet.normal η l) +
        inner ℝ (fderiv ℝ B (η l) (fderiv ℝ (fderiv ℝ B) (η l) v (Frenet.binormal η l)))
          (Frenet.binormal η l)) +
      2 * (inner ℝ (fderiv ℝ (fderiv ℝ B) (η l) v (deriv η l)) (fderiv ℝ B (η l) (deriv η l)) +
        inner ℝ (fderiv ℝ (fderiv ℝ B) (η l) v (Frenet.normal η l))
          (fderiv ℝ B (η l) (Frenet.normal η l)) +
        inner ℝ (fderiv ℝ (fderiv ℝ B) (η l) v (Frenet.binormal η l))
          (fderiv ℝ B (η l) (Frenet.binormal η l))) ∧
    fderiv ℝ (cubeFrame B t n) (η l) v =
      (inner ℝ (fderiv ℝ (fderiv ℝ B) (η l) v (fderiv ℝ B (η l) (deriv η l)))
            (fderiv ℝ B (η l) (deriv η l)) +
          inner ℝ (fderiv ℝ B (η l) (fderiv ℝ (fderiv ℝ B) (η l) v (deriv η l)))
            (fderiv ℝ B (η l) (deriv η l)) +
          inner ℝ (fderiv ℝ B (η l) (fderiv ℝ B (η l) (deriv η l)))
            (fderiv ℝ (fderiv ℝ B) (η l) v (deriv η l))) +
      (inner ℝ (fderiv ℝ (fderiv ℝ B) (η l) v (fderiv ℝ B (η l) (Frenet.normal η l)))
            (fderiv ℝ B (η l) (Frenet.normal η l)) +
          inner ℝ (fderiv ℝ B (η l) (fderiv ℝ (fderiv ℝ B) (η l) v (Frenet.normal η l)))
            (fderiv ℝ B (η l) (Frenet.normal η l)) +
          inner ℝ (fderiv ℝ B (η l) (fderiv ℝ B (η l) (Frenet.normal η l)))
            (fderiv ℝ (fderiv ℝ B) (η l) v (Frenet.normal η l))) +
      (inner ℝ (fderiv ℝ (fderiv ℝ B) (η l) v (fderiv ℝ B (η l) (Frenet.binormal η l)))
            (fderiv ℝ B (η l) (Frenet.binormal η l)) +
          inner ℝ (fderiv ℝ B (η l) (fderiv ℝ (fderiv ℝ B) (η l) v (Frenet.binormal η l)))
            (fderiv ℝ B (η l) (Frenet.binormal η l)) +
          inner ℝ (fderiv ℝ B (η l) (fderiv ℝ B (η l) (Frenet.binormal η l)))
            (fderiv ℝ (fderiv ℝ B) (η l) v (Frenet.binormal η l))) := by
  have hE := H.equilibrium
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hxU := H.subset (hη.mem l)
  have hT := hu l
  have hN := Frenet3.norm_normal hk l
  have hTN := Frenet3.inner_tangent_normal hs hu hk l
  rw [sqFrame_frame_eq B ht hn htn hT hN hTN, cubeFrame_frame_eq B ht hn htn hT hN hTN,
    Frenet3.binormal_eq]
  exact ⟨fderiv_sqFrame_apply hE hxU hT hN hTN v, fderiv_cubeFrame_apply hE hxU _ _ v⟩


/-- The data for `frame_sums_deriv` at `η l`: the frame `(T, N, L)`, the matrix of `DB` and the
symmetry of `D²B`. -/
theorem core_frame_data (l : ℝ) :
    ‖deriv η l‖ = 1 ∧ ‖Frenet.normal η l‖ = 1 ∧ inner ℝ (deriv η l) (Frenet.normal η l) = 0 ∧
    fderiv ℝ B (η l) (deriv η l) = Frenet.curvature η l • Frenet.normal η l ∧
    fderiv ℝ B (η l) (Frenet.normal η l) = Frenet.curvature η l • deriv η l +
      (-xf η l) • Frenet.normal η l +
      (lam - Frenet.torsion η l) • cross (deriv η l) (Frenet.normal η l) ∧
    fderiv ℝ B (η l) (cross (deriv η l) (Frenet.normal η l)) =
      (-Frenet.torsion η l) • Frenet.normal η l +
      xf η l • cross (deriv η l) (Frenet.normal η l) ∧
    ∀ u v : E3, fderiv ℝ (fderiv ℝ B) (η l) u v = fderiv ℝ (fderiv ℝ B) (η l) v u := by
  have hE := H.equilibrium
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hxU := H.subset (hη.mem l)
  have hBz : ContDiffAt ℝ ∞ B (η l) := contDiffAt_of_on hE hE.field_smooth hxU
  have hN := fderiv_field_normal H hη hlam l
  have hL := fderiv_field_binormal H hη hlam l
  rw [Frenet3.binormal_eq] at hN hL
  exact ⟨hu l, Frenet3.norm_normal hk l, Frenet3.inner_tangent_normal hs hu hk l,
    fderiv_field_tangent H hη l, hN, hL, hBz.isSymmSndFDerivAt (by simp)⟩

/-- `dΦ(V) = -4(4wτx + 2wτ' + 2λ²τ' - 10λττ' - 2λxx' + λx'' + 12τ²τ' + 8τxx' - 2τx'' +
4τ'x² + 2τ''x)` at `η l`, in any frame. -/
theorem fderiv_sqFrame_V (l : ℝ) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) :
    fderiv ℝ (sqFrame B t n) (η l) (Moments.V B (η l)) =
      -4 * (4 * Frenet.curvature η l ^ 2 * Frenet.torsion η l * xf η l +
        2 * Frenet.curvature η l ^ 2 * deriv (Frenet.torsion η) l +
        2 * lam ^ 2 * deriv (Frenet.torsion η) l -
        10 * lam * Frenet.torsion η l * deriv (Frenet.torsion η) l -
        2 * lam * xf η l * deriv (xf η) l + lam * deriv (deriv (xf η)) l +
        12 * Frenet.torsion η l ^ 2 * deriv (Frenet.torsion η) l +
        8 * Frenet.torsion η l * xf η l * deriv (xf η) l -
        2 * Frenet.torsion η l * deriv (deriv (xf η)) l +
        4 * deriv (Frenet.torsion η) l * xf η l ^ 2 +
        2 * deriv (deriv (Frenet.torsion η)) l * xf η l) := by
  obtain ⟨hT1, hN1, hTN, hMT, hMN, hML, hsym⟩ := core_frame_data H hη hlam l
  have hk : Frenet.curvature η l ≠ 0 := (H.curvature_pos hη l).ne'
  obtain ⟨-, hTN2, hTL2⟩ := second_frame_tangent H hη hlam l
  obtain ⟨-, hNL2, hLL2⟩ := second_frame_normal H hη hlam l
  rw [Frenet3.binormal_eq] at hTL2 hNL2 hLL2
  rw [← hsym] at hTL2 hNL2
  rw [V_eq H hη l, map_smul, smul_eq_mul, (frame_sums_deriv_param H hη l ht hn htn _).1,
    Frenet3.binormal_eq,
    (frame_sums_deriv (fderiv ℝ B (η l)) _ hT1 hN1 hTN hMT hMN hML hTL2 hNL2 hLL2).1]
  field_simp
  ring

/-- `dΦ₃(V) = 3w(4τx² + 2τx' + 4τ'x + τ'')` at `η l`, in any frame. -/
theorem fderiv_cubeFrame_V (l : ℝ) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) :
    fderiv ℝ (cubeFrame B t n) (η l) (Moments.V B (η l)) =
      3 * Frenet.curvature η l ^ 2 * (4 * Frenet.torsion η l * xf η l ^ 2 +
        2 * Frenet.torsion η l * deriv (xf η) l + 4 * deriv (Frenet.torsion η) l * xf η l +
        deriv (deriv (Frenet.torsion η)) l) := by
  obtain ⟨hT1, hN1, hTN, hMT, hMN, hML, hsym⟩ := core_frame_data H hη hlam l
  have hk : Frenet.curvature η l ≠ 0 := (H.curvature_pos hη l).ne'
  obtain ⟨-, hTN2, hTL2⟩ := second_frame_tangent H hη hlam l
  obtain ⟨-, hNL2, hLL2⟩ := second_frame_normal H hη hlam l
  rw [Frenet3.binormal_eq] at hTL2 hNL2 hLL2
  rw [← hsym] at hTL2 hNL2
  rw [V_eq H hη l, map_smul, smul_eq_mul, (frame_sums_deriv_param H hη l ht hn htn _).2,
    Frenet3.binormal_eq,
    (frame_sums_deriv (fderiv ℝ B (η l)) _ hT1 hN1 hTN hMT hMN hML hTL2 hNL2 hLL2).2]
  field_simp
  ring

/-- `dΦ(W)` at `η l`, in any frame, with `dλ(W)`. -/
theorem fderiv_sqFrame_W (l : ℝ) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) :
    fderiv ℝ (sqFrame B t n) (η l) (Moments.W η l) =
      2 * lam * fderiv ℝ (parallelCurrentCoeff B) (η l) (Moments.W η l) -
        4 * Frenet.torsion η l * fderiv ℝ (parallelCurrentCoeff B) (η l) (Moments.W η l) +
        16 * Frenet.curvature η l ^ 2 - 2 * lam ^ 2 - 16 * lam * Frenet.torsion η l +
        32 * Frenet.torsion η l ^ 2 + 24 * xf η l ^ 2 - 8 * deriv (xf η) l +
        (4 * lam ^ 2 * Frenet.torsion η l ^ 2 - 4 * lam ^ 2 * xf η l ^ 2 -
          4 * lam ^ 2 * deriv (xf η) l - 16 * lam * Frenet.torsion η l ^ 3 +
          16 * lam * Frenet.torsion η l * xf η l ^ 2 +
          24 * lam * Frenet.torsion η l * deriv (xf η) l -
          24 * lam * deriv (Frenet.torsion η) l * xf η l +
          4 * lam * deriv (deriv (Frenet.torsion η)) l + 16 * Frenet.torsion η l ^ 4 -
          32 * Frenet.torsion η l ^ 2 * deriv (xf η) l +
          64 * Frenet.torsion η l * deriv (Frenet.torsion η) l * xf η l -
          8 * Frenet.torsion η l * deriv (deriv (Frenet.torsion η)) l - 16 * xf η l ^ 4 +
          32 * xf η l ^ 2 * deriv (xf η) l - 8 * xf η l * deriv (deriv (xf η)) l) /
          Frenet.curvature η l ^ 2 := by
  obtain ⟨hT1, hN1, hTN, hMT, hMN, hML, hsym⟩ := core_frame_data H hη hlam l
  have hk : Frenet.curvature η l ≠ 0 := (H.curvature_pos hη l).ne'
  obtain ⟨-, hTN2, -⟩ := second_frame_tangent H hη hlam l
  obtain ⟨hNN2, hNL2, -⟩ := second_frame_normal H hη hlam l
  rw [Frenet3.binormal_eq] at hTN2 hNN2 hNL2
  rw [← hsym] at hTN2
  unfold Moments.W
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    (frame_sums_deriv_param H hη l ht hn htn _).1, Frenet3.binormal_eq,
    (frame_sums_deriv (fderiv ℝ B (η l)) _ hT1 hN1 hTN hMT hMN hML hTN2 hNN2 hNL2).1]
  field_simp
  ring

/-- `dΦ₃(W) = -3(6wx - 2λτx - 3λτ' + 4τ²x + 8ττ' + 2xx' - x'')` at `η l`, in any frame. -/
theorem fderiv_cubeFrame_W (l : ℝ) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) :
    fderiv ℝ (cubeFrame B t n) (η l) (Moments.W η l) =
      -3 * (6 * Frenet.curvature η l ^ 2 * xf η l - 2 * lam * Frenet.torsion η l * xf η l -
        3 * lam * deriv (Frenet.torsion η) l + 4 * Frenet.torsion η l ^ 2 * xf η l +
        8 * Frenet.torsion η l * deriv (Frenet.torsion η) l + 2 * xf η l * deriv (xf η) l -
        deriv (deriv (xf η)) l) := by
  obtain ⟨hT1, hN1, hTN, hMT, hMN, hML, hsym⟩ := core_frame_data H hη hlam l
  have hk : Frenet.curvature η l ≠ 0 := (H.curvature_pos hη l).ne'
  obtain ⟨-, hTN2, -⟩ := second_frame_tangent H hη hlam l
  obtain ⟨hNN2, hNL2, -⟩ := second_frame_normal H hη hlam l
  rw [Frenet3.binormal_eq] at hTN2 hNN2 hNL2
  rw [← hsym] at hTN2
  unfold Moments.W
  rw [map_smul, smul_eq_mul, (frame_sums_deriv_param H hη l ht hn htn _).2,
    Frenet3.binormal_eq,
    (frame_sums_deriv (fderiv ℝ B (η l)) _ hT1 hN1 hTN hMT hMN hML hTN2 hNN2 hNL2).2]
  field_simp
  ring

end Core

end QS.ZeroMoment
