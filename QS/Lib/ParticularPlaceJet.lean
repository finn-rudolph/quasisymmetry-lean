module

public import QS.Lib.ParticularPlaceScale
public import QS.Lib.ParticularPlaceCWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Nominal coefficients of derivative jets. If the rising product
vanishes, the asserted scaled derivative simply has limit zero. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k t s f : F} {h : Curve F k}
    {v : Valuation F ℤᵐ⁰} {d D y Y : ℤ} {a b A : ℂ}

def rise (a b A : ℂ) : ℕ → ℂ
  | 0 => A
  | j + 1 => (j * a + b) * rise a b A j

theorem jet_limit (ht : t ≠ 0) (hs : s ≠ 0) (l : Scale h v (t ^ d * s ^ D))
    (ha : HasLimit v ((t ^ d * s ^ D) * (h.diff (t ^ d * s ^ D) / (t ^ d * s ^ D))) (-a))
    (hb : HasLimit v ((t ^ d * s ^ D) * (h.diff (t ^ y * s ^ Y) / (t ^ y * s ^ Y))) (-b))
    (hf : HasLimit v ((t ^ y * s ^ Y) * f) A) (j : ℕ) :
    HasLimit v ((t ^ (y + j * d) * s ^ (Y + j * D)) * h.diff^[j] f) (rise a b A j) := by
  have hh (i : ℕ) :
      t ^ d * s ^ D * (t ^ (y + i * d) * s ^ (Y + i * D)) =
      t ^ (y + (i + 1 : ℕ) * d) * s ^ (Y + (i + 1 : ℕ) * D) := by
    push_cast
    rw [mul_mul_mul_comm, ← zpow_add₀ ht, ← zpow_add₀ hs]
    ring_nf
  have hn (i : ℕ) : t ^ (y + i * d) * s ^ (Y + i * D) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ hs)
  have hl (i : ℕ) : HasLimit v ((t ^ d * s ^ D) *
      (h.diff (t ^ (y + i * d) * s ^ (Y + i * D)) / (t ^ (y + i * d) * s ^ (Y + i * D))))
      (-(i * a + b)) := by
    induction i with
    | zero => simpa using hb
    | succ i ih =>
      have he := Scale.log_mul l.ne (hn i) ha ih
      rw [hh] at he
      rw [show -(((i + 1 : ℕ) : ℂ) * a + b) = -a + -(i * a + b) by push_cast; ring]
      exact he
  induction j with
  | zero => simpa [rise] using hf
  | succ j ih =>
    have he := l.deriv (hn j) (hl j) ih
    rw [hh, neg_neg] at he
    rw [Function.iterate_succ_apply', rise]
    exact he

def amplitudes (c : ℕ → ℂ) (K X P T a b : ℂ) : ℕ → ℂ
  | 0 => K
  | 1 => K⁻¹
  | 4 => X
  | 5 => P
  | 6 => rise a a P 1
  | 7 => rise a a P 2
  | 8 => rise a a P 3
  | 9 => rise a a P 4
  | 10 => rise a a P 5
  | 11 => rise a a P 6
  | 12 => T
  | 13 => rise a b T 1
  | 14 => rise a b T 2
  | 15 => rise a b T 3
  | 16 => rise a b T 4
  | 17 => rise a b T 5
  | 18 => rise a b T 6
  | 19 | 20 | 21 | 22 | 23 | 24 => 0
  | i => c i

end

end QS.PressurePlace.Face
