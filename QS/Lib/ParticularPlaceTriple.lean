module

public import QS.Lib.ParticularPlaceThree
public import QS.Lib.ParticularPlaceJet
import Mathlib.Tactic.Ring

/-! Charts with independent orders for differentiation, x, p and Y,
including a third scale. A signed chart can put the shifted tilt and
the smaller signed component into different filtrations. -/

@[expose] public section

namespace QS.PressurePlace.Face

open scoped LaurentSeries WithZero

def wt (k x D P Y : ℤ) : ℕ → ℤ
  | 0 => k
  | 1 => -k
  | 4 => x
  | 5 => P + 0 * D
  | 6 => P + 1 * D
  | 7 => P + 2 * D
  | 8 => P + 3 * D
  | 9 => P + 4 * D
  | 10 => P + 5 * D
  | 11 => P + 6 * D
  | 12 => Y + 0 * D
  | 13 => Y + 1 * D
  | 14 => Y + 2 * D
  | 15 => Y + 3 * D
  | 16 => Y + 4 * D
  | 17 => Y + 5 * D
  | 18 => Y + 6 * D
  | _ => 0

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k t s g f D W : F} {h : Curve F k}
    {v : Valuation F ℤᵐ⁰} {d e j l m n : ℤ} {a b A : ℂ}

theorem jet3 (ht : t ≠ 0) (hs : s ≠ 0) (hg : g ≠ 0)
    (hD : t ^ d * s ^ e * g ^ j = D) (hW : t ^ l * s ^ m * g ^ n = W)
    (z : Scale h v D)
    (ha : HasLimit v (D * (h.diff D / D)) (-a))
    (hb : HasLimit v (D * (h.diff W / W)) (-b))
    (hf : HasLimit v (W * f) A) (i : ℕ) :
    HasLimit v (t ^ (l + i * d) * (s ^ (m + i * e) * (g ^ (n + i * j) * h.diff^[i] f)))
      (rise a b A i) := by
  have hw : W ≠ 0 := hW ▸ mul_ne_zero (mul_ne_zero (zpow_ne_zero l ht) (zpow_ne_zero m hs))
    (zpow_ne_zero n hg)
  have hh := jet_limit (d := 1) (D := 0) (y := 0) (Y := 1) (h := h) (v := v)
    (a := a) (b := b) (f := f) (A := A) z.ne hw (by simpa using z)
    (by simpa using ha) (by simpa using hb) (by simpa using hf) i
  simp only [zero_add, add_zero, mul_zero, mul_one, zpow_natCast, zpow_one] at hh
  have hz (x : F) (q : ℤ) : (x ^ q) ^ i = x ^ ((i : ℤ) * q) := by
    rw [mul_comm, zpow_mul, zpow_natCast]
  rw [← hD, ← hW, mul_pow, mul_pow, hz, hz, hz] at hh
  rw [zpow_add₀ ht, zpow_add₀ hs, zpow_add₀ hg]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

end QS.PressurePlace.Face
