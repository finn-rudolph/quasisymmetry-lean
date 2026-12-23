module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Calculus of explicit curves `s ↦ !₂[f s, g s, h s]` in `E3`, componentwise.
Used in `ZeroMomentExampleCircle`. -/

public section

namespace QS

theorem hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun s => (!₂[f s, g s, h s] : E3)) (!₂[f', g', h'] : E3) x := by
  have hφ : HasDerivAt (fun s => ![f s, g s, h s]) ![f', g', h'] x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hf
    · simpa using hg
    · simpa using hh
  have H := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (![f x, g x, h x])).comp_hasDerivAt x hφ
  exact H

theorem contDiff_vec3 {n : WithTop ℕ∞} {f g h : ℝ → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hh : ContDiff ℝ n h) : ContDiff ℝ n (fun s => (!₂[f s, g s, h s] : E3)) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg
  · simpa using hh

theorem norm_vec3_eq {a b c r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 + c ^ 2 = r ^ 2) :
    ‖(!₂[a, b, c] : E3)‖ = r := by
  have hsq := norm_sq_eq_coords (!₂[a, b, c] : E3)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hsq
  rw [h] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp hsq

end QS
