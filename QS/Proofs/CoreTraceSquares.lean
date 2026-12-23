module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A radial Carleman estimate in three dimensions, by completion of squares.
Here s is squared distance, n the exponent, L the Euler derivative, G the
squared gradient norm, and D the Laplacian. The scalar expression `bulk` is
s times the divergence of the multiplier divided by its weight. -/

public section
noncomputable section
namespace QS.CoreTrace.Radial

@[expose] def h (n s : ℝ) := n * (1 - s)
@[expose] def u (n s : ℝ) := h n s - 1 / 2
@[expose] def d (n s : ℝ) := -u n s - s
@[expose] def c (n s : ℝ) := 2 * h n s * u n s - 2 * s * (n - 1)
@[expose] def dc (n s : ℝ) := -4 * h n s * n - n + 2

@[expose] def bulk (n s f L G D : ℝ) :=
  2 * s * (L + d n s * f) * D - 2 * s ^ 2 * G -
    4 * h n s * L ^ 2 + (-4 * h n s * d n s + 4 * s * (n - 1) + 2 * c n s) * f * L +
      ((1 - 2 * h n s) * c n s + 2 * s * dc n s) * f ^ 2

theorem squares (n s f L G D : ℝ) :
    s ^ 2 * D ^ 2 - n * bulk n s f L G D =
    (s * D - n * (L + d n s * f)) ^ 2 +
    n * (2 * h n s - n) * (L + d n s * f) ^ 2 +
    2 * n * h n s * (L - u n s * f) ^ 2 + 2 * n * s ^ 2 * G +
    n * s * (4 * h n s * n * s + 2 * h n s * (3 - s) + 4 * n - 6) * f ^ 2 := by
  unfold bulk dc c d u h
  ring

theorem bulk_le {n s : ℝ} (hn : 2 ≤ n) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2)
    (f L G D : ℝ) :
    n * bulk n s f L G D + 2 * n * s ^ 2 * (G + f ^ 2) ≤ s ^ 2 * D ^ 2 := by
  have hn0 : 0 ≤ n := by linarith
  have hh : 0 ≤ h n s := mul_nonneg hn0 (by linarith)
  have hm : 0 ≤ 2 * h n s - n := by unfold h; nlinarith
  have hp : 0 ≤ 4 * h n s * n * s + 2 * h n s * (3 - s) + 4 * n - 6 - 2 * s := by
    have : 0 ≤ 3 - s := by linarith
    linarith [show 0 ≤ 4 * h n s * n * s by positivity,
      show 0 ≤ 2 * h n s * (3 - s) by positivity]
  have he := squares n s f L G D
  have h1 := sq_nonneg (s * D - n * (L + d n s * f))
  have h2 : 0 ≤ n * (2 * h n s - n) * (L + d n s * f) ^ 2 := by positivity
  have h3 : 0 ≤ 2 * n * h n s * (L - u n s * f) ^ 2 := by positivity
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg hn0 hs) hp) (sq_nonneg f)
  linarith only [he, h1, h2, h3, h4]

end QS.CoreTrace.Radial
end
