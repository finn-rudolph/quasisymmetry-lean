module

public import QS.Lib.ParticularPlaceExtra
public import QS.Lib.ParticularPlaceSignTransfer
public import QS.Lib.ParticularPlaceJet
public import QS.Lib.ParticularPlacePolarBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Derivative limits with independent scales for the two signed
components and for D. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Rows
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k r s g t w p q f : F} {h : Curve F k}
  {v : Valuation F ℤᵐ⁰} {a b d A : ℂ}

theorem rise_lim (l : Scale h v t) (hw : w ≠ 0)
    (hl : HasLimit v (t * (h.diff t / t)) (-d))
    (ha : HasLimit v (t * (h.diff w / w)) (-a))
    (hf : HasLimit v (w * f) A) (j : ℕ) :
    HasLimit v (t ^ j * w * h.diff^[j] f) (rise d a A j) := by
  have hu : Scale h v (t ^ (1 : ℤ) * w ^ (0 : ℤ)) := by simpa using l
  simpa using jet_limit (y := 0) (Y := 1) (a := d) (b := a) (f := f) (A := A)
    l.ne hw hu (by simpa using hl) (by simpa using ha) (by simpa using hf) j

theorem three_pow (hr : r ≠ 0) (hs : s ≠ 0) (hg : g ≠ 0) (A B C : ℤ) (j : ℕ) (z : F) :
    r ^ (A + j) * (s ^ (B + j) * (g ^ (C + j) * z)) =
      (r * s * g) ^ j * (r ^ A * s ^ B * g ^ C) * z := by
  rw [zpow_add₀ hr, zpow_add₀ hs, zpow_add₀ hg, zpow_natCast, zpow_natCast, zpow_natCast,
    mul_pow, mul_pow]
  ring

noncomputable def polarValue (c : ℕ → ℂ) (K X Q d a b : ℂ) : ℕ → ℂ
  | 0 => K
  | 1 => K⁻¹
  | 4 => X
  | 5 => 1
  | 6 => rise d a 1 1
  | 7 => rise d a 1 2
  | 8 => rise d a 1 3
  | 9 => rise d a 1 4
  | 10 => rise d a 1 5
  | 11 => rise d a 1 6
  | 12 => Q
  | 13 => rise d b Q 1
  | 14 => rise d b Q 2
  | 15 => rise d b Q 3
  | 16 => rise d b Q 4
  | 17 => rise d b Q 5
  | 18 => rise d b Q 6
  | 19 | 20 | 21 | 22 | 23 | 24 => 0
  | i => c i

variable {K X Q : ℂ} {c : ℕ → ℂ} {E : ℤ} {x : F}

theorem polar_p (hr : r ≠ 0) (hs : s ≠ 0) (hg : g ≠ 0)
    (l : Scale h v (r * s * g))
    (hl : HasLimit v ((r * s * g) * (h.diff (r * s * g) / (r * s * g))) (-d))
    (ha : HasLimit v ((r * s * g) * (h.diff r / r)) (-a))
    (hf : HasLimit v (r * p) 1) (j : ℕ) :
    HasLimit v (r ^ ((1 : ℤ) + j) * (s ^ ((0 : ℤ) + j) *
      (g ^ ((0 : ℤ) + j) * h.diff^[j] p))) (rise d a 1 j) := by
  rw [three_pow hr hs hg, zpow_zero, zpow_zero, zpow_one, mul_one, mul_one]
  exact rise_lim l hr hl ha hf j

theorem polar_q (hr : r ≠ 0) (hs : s ≠ 0) (hg : g ≠ 0)
    (l : Scale h v (r * s * g))
    (hl : HasLimit v ((r * s * g) * (h.diff (r * s * g) / (r * s * g))) (-d))
    (hb : HasLimit v ((r * s * g) * (h.diff (r⁻¹ * s ^ E * g⁻¹) / (r⁻¹ * s ^ E * g⁻¹))) (-b))
    (hf : HasLimit v (r⁻¹ * s ^ E * g⁻¹ * q) Q) (j : ℕ) :
    HasLimit v (r ^ ((-1 : ℤ) + j) * (s ^ (E + j) *
      (g ^ ((-1 : ℤ) + j) * h.diff^[j] q))) (rise d b Q j) := by
  rw [three_pow hr hs hg, zpow_neg_one, zpow_neg_one]
  exact rise_lim l (mul_ne_zero (mul_ne_zero (inv_ne_zero hr) (zpow_ne_zero _ hs))
    (inv_ne_zero hg)) hl hb hf j

end QS.PressurePlace.Face
