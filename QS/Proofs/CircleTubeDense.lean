module

public import QS.Defs.CoreAction
public import QS.Defs.CoreRotation
public import QS.Defs.NormalJets
public import QS.Statements.PrimitiveRanks
public import QS.Statements.FormalRotation
public import QS.Statements.BinormalTraceRotation
public import QS.Statements.BinormalKernelRotation
public import QS.Statements.ZeroHessianRotation
import QS.Proofs.CoreRotationBasics
import QS.Proofs.CircleTubeGeometry
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The case of `CircleRotation` with nonzero speed dense near the core. `FormalRotation` gives
formal agreement with one signed normal `n`. `PrimitiveRanks` gives one rank `d` and sign `σ` on
the core. A nonzero binormal entry `⟨n, H n⟩` at one core point allows us to apply
`BinormalTraceRotation`. Otherwise rank two contradicts definiteness since `n ⊥ K`. In rank one,
semidefiniteness forces `H n = 0`, so `BinormalKernelRotation` applies. In rank zero we use
`ZeroHessianRotation`. This proves `near_of_dense`. Then `tube_of_near` turns the neighborhood
into a cutoff. -/

namespace QS

/-- A semidefinite symmetric operator that vanishes on the diagonal at `n` kills `n`. -/
public theorem apply_eq_zero_of_semidefinite (H : E3 →L[ℝ] E3) {σ : ℝ} (hσ : σ ≠ 0)
    (sym : ∀ u v : E3, inner ℝ u (H v) = inner ℝ v (H u))
    (semi : ∀ v : E3, 0 ≤ σ * inner ℝ v (H v)) {n : E3} (hn : inner ℝ n (H n) = 0) :
    H n = 0 := by
  have key : ∀ v : E3, inner ℝ v (H n) = 0 := by
    intro v
    set b := σ * inner ℝ v (H n) with hb
    set c := σ * inner ℝ v (H v) with hc
    have quad : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * c := by
      intro t
      have h := semi (n + t • v)
      have expand : inner ℝ (n + t • v) (H (n + t • v)) =
          inner ℝ n (H n) + 2 * t * inner ℝ v (H n) + t ^ 2 * inner ℝ v (H v) := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right]
        rw [sym n v]
        ring
      rw [expand, hn] at h
      have : σ * (0 + 2 * t * inner ℝ v (H n) + t ^ 2 * inner ℝ v (H v)) =
          2 * t * b + t ^ 2 * c := by rw [hb, hc]; ring
      linarith
    have hb0 : b = 0 := by
      set M := |c| + 1 with hM
      have hMpos : 0 < M := by positivity
      have hcM : c ≤ M - 1 := by rw [hM]; linarith [le_abs_self c]
      have h := quad (-b / M)
      have h' : 0 ≤ (2 * (-b / M) * b + (-b / M) ^ 2 * c) * M ^ 2 := by positivity
      have hid : (2 * (-b / M) * b + (-b / M) ^ 2 * c) * M ^ 2 = -2 * b ^ 2 * M + b ^ 2 * c := by
        field_simp
      rw [hid] at h'
      have : b ^ 2 * c ≤ b ^ 2 * (M - 1) := mul_le_mul_of_nonneg_left hcM (sq_nonneg b)
      have hb2 : b ^ 2 * (M + 1) ≤ 0 := by nlinarith
      have hb2' : b ^ 2 ≤ 0 := by
        by_contra hcon
        have : 0 < b ^ 2 * (M + 1) := mul_pos (not_le.mp hcon) (by linarith)
        linarith
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (le_antisymm hb2' (sq_nonneg b))
    exact (mul_eq_zero.mp hb0).resolve_left hσ
  have := key (H n)
  rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this

/-- The dense branch: one signed normal of the circle gives equality near the whole core. -/
public theorem near_of_dense (ranks : PrimitiveRanks) (formal : FormalRotation)
    (trace : BinormalTraceRotation) (kernel : BinormalKernelRotation)
    (zeroH : ZeroHessianRotation)
    {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (fill : IsAngularFilling U Γ B p s I) (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (circle : IsAxisCircle Γ o e r) (dense : DenseNonzeroSpeedNearCore I a) :
    ∃ n : E3, (n = e ∨ n = -e) ∧ MatchesRotationNearCore U Γ K o n := by
  obtain ⟨⟨n, sign, flat⟩, _⟩ := formal _ _ _ _ _ _ fill _ _ _ _ _ _ _ _ core o e r circle dense
  have oriented : IsAxisCircle Γ o n r := by
    rcases sign with rfl | rfl
    · exact circle
    · exact circle.neg
  refine ⟨n, sign, ?_⟩
  by_cases entry : ∃ x ∈ Γ, inner ℝ n (primitiveHessian Ψ x n) ≠ 0
  · exact trace _ _ _ _ _ _ fill _ _ _ _ _ _ _ _ core o n r oriented flat entry
  push Not at entry
  obtain ⟨_, _, d, σ, sig, _, _⟩ := ranks _ _ _ _ _ _ fill _ _ _ _ _ _ _ _ core
  have hσ : σ ≠ 0 := by
    rcases sig.sign with h | h <;> rw [h] <;> norm_num
  rcases sig.cases with d0 | d1 | d2
  · exact zeroH _ _ _ _ _ _ fill _ _ _ _ _ _ _ _ core o n r oriented flat
      fun x hx => (sig.rank x hx).trans d0
  · refine kernel _ _ _ _ _ _ fill _ _ _ _ _ _ _ _ core o n r oriented flat
      fun x hx => ⟨(sig.rank x hx).trans d1, ?_⟩
    exact apply_eq_zero_of_semidefinite _ hσ (sig.symmetric x hx) (sig.semidefinite x hx)
      (entry x hx)
  · exfalso
    obtain ⟨γ, L, _, image, _⟩ := fill.axis.2
    have hx₀ : γ 0 ∈ Γ := image ▸ Set.mem_range_self 0
    have hK : K (γ 0) = rotationField o n (γ 0) :=
      sub_eq_zero.mp (DFunLike.congr_fun (flat _ hx₀ 0) 0)
    have hperp : inner ℝ n (K (γ 0)) = 0 := by
      rw [hK, rotationField, real_inner_comm, inner_cross_self_left]
    have hn : n ≠ 0 := by
      intro h
      have := oriented.1
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hlt := sig.definite d2 _ hx₀ n hperp hn
    rw [entry _ hx₀, mul_zero] at hlt
    exact lt_irrefl _ hlt

/-- Equality near the whole core gives the tube in `CircleRotation` at some cutoff. -/
public theorem tube_of_near {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (fill : IsAngularFilling U Γ B p s I) {K : E3 → E3} {o n : E3}
    (near : MatchesRotationNearCore U Γ K o n) :
    ∃ t₀ ∈ I, IsBandInterval I (I ∩ Set.Iio t₀) ∧
      IsOpen (Γ ∪ {x | x ∈ U \ Γ ∧ s x < t₀}) ∧ Set.EqOn K (rotationField o n) Γ ∧
      MatchesRotationOn (U \ Γ) s (I ∩ Set.Iio t₀) K o n := by
  obtain ⟨W, op, inc, _, eq⟩ := near
  obtain ⟨t₀, ht₀, sub⟩ := fill.shrinking W op inc
  refine ⟨t₀, ht₀, isBandInterval_Iio fill.label.interval_open fill.label.interval_connected ht₀,
    fill.isOpen_tube ht₀, eq.mono inc, ?_⟩
  intro t ht x hx
  exact eq (sub (Or.inr ⟨hx.1, hx.2.le.trans ht.2.le⟩))

end QS
