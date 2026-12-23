module

public import QS.Proofs.ZeroJoinMeridianEquiv
import Mathlib.Tactic.Module

/-! From the scalar y,d,u modes to the Cartesian estimate in `ZeroPairingJoin`.
Using R - L T as the third vector incorporates a = y - L u directly.
The coefficient bound is independent of frequency and of the slab width. -/

@[expose] public section

namespace QS.Meridian

open Set Real
open scoped ContDiff

noncomputable def mode (f : Meridian) (g : E3 → ℝ) (x : E3) (n : ℤ) :=
  fourierCoeffOn two_pi_pos (fun φ => (g (rotatePoint f.o f.e φ x) : ℂ)) n

noncomputable def W (f : Meridian) (x : E3) := f.R x + (-f.L x) • f.T x

namespace Regular

variable {f : Meridian} {U : Set E3} (h : f.Regular U) {v : E3 → E3} {x : E3}
include h

theorem equiv_W (hx : x ∈ U) : IsEquivariantAlong f.o f.e f.W x := fun φ => by
  rw [W, f.equiv_R x φ, h.inv_L hx, h.equiv_T hx φ, W, rotateVector_add, rotateVector_smul]

theorem smooth_W : ContDiffOn ℝ ∞ f.W U :=
  f.smooth_R.contDiffOn.add (h.smooth_L.neg.smul h.smooth_T)

theorem decompose_y (hx : x ∈ U) (v : E3 → E3) :
    v x = f.y v x • f.T x + f.d v x • f.N x + f.u v x • f.W x := by
  refine (h.decompose hx v).trans ?_
  rw [y, W]
  module

theorem azimuthalMode_eq (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) (i : Fin 3) (n : ℤ) :
    azimuthalMode f.o f.e v x i n =
      (f.T x i : ℂ) * f.mode (f.y v) x n + (f.N x i : ℂ) * f.mode (f.d v) x n +
        (f.W x i : ℂ) * f.mode (f.u v) x n := by
  have hc : ∀ {g : E3 → ℝ}, ContDiffOn ℝ ∞ g U →
      Continuous fun φ => g (rotatePoint f.o f.e φ x) := fun {g} hg =>
    hg.continuousOn.comp_continuous (continuous_rotatePoint_angle f.o f.e x) (h.stable x hx)
  refine Eq.trans ?_ (azimuthalMode_frame h.unit (h.equiv_T hx) (h.equiv_N hx) (h.equiv_W hx)
    (f₁ := f.y v) (f₂ := f.d v) (f₃ := f.u v)
    (hc (h.smooth_y hv)) (hc (h.smooth_d hv)) (hc (h.smooth_u hv)) i n)
  unfold azimuthalMode
  congr 1
  funext φ
  simp only [rotatingPullback, ← h.decompose_y (h.stable x hx φ) v]

theorem mode_bound {C : Set E3} (hc : IsCompact C) (hu : C ⊆ U) :
    ∃ L > 0, ∀ v : E3 → E3, ContDiffOn ℝ ∞ v U →
      ∀ x ∈ C, ∀ i : Fin 3, ∀ n : ℤ, ∀ M : ℝ,
      ‖f.mode (f.y v) x n‖ ≤ M → ‖f.mode (f.d v) x n‖ ≤ M → ‖f.mode (f.u v) x n‖ ≤ M →
        ‖azimuthalMode f.o f.e v x i n‖ ≤ L * M := by
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn (h.smooth_W.continuousOn.mono hu)
  refine ⟨2 + |K|, by positivity, fun v hv x hx i n M hy hd h₀ => ?_⟩
  have ht : ‖(f.T x i : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le (f.T x) i).trans (h.norm_T (hu hx)).le
  have hn : ‖(f.N x i : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le (f.N x) i).trans (h.norm_N (hu hx)).le
  have hw : ‖(f.W x i : ℂ)‖ ≤ |K| := by
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le (f.W x) i).trans ((hK x hx).trans (le_abs_self _))
  rw [h.azimuthalMode_eq hv (hu hx)]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul]
  calc _ ≤ 1 * M + 1 * M + |K| * M :=
            add_le_add (add_le_add (mul_le_mul ht hy (norm_nonneg _) zero_le_one)
              (mul_le_mul hn hd (norm_nonneg _) zero_le_one))
              (mul_le_mul hw h₀ (norm_nonneg _) (abs_nonneg _))
    _ = _ := by ring

end Regular
end QS.Meridian
