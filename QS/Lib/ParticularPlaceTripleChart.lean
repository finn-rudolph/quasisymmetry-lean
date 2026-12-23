module

public import QS.Lib.ParticularPlaceTriple
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace.Face

open scoped LaurentSeries WithZero
open Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y t s g D W V : F} {h : Curve F k}
    {v : Valuation F ℤᵐ⁰} {d e j l m n y z r i o w I O U : ℤ} {a c K X P T : ℂ}

theorem chart3 (u : ℕ → ℂ) (ht : t ≠ 0) (hs : s ≠ 0) (hg : g ≠ 0)
    (ht' : v t < 1) (hs' : v s < 1)
    (hD : t ^ d * s ^ e * g ^ j = D) (hW : t ^ l * s ^ m * g ^ n = W)
    (hV : t ^ y * s ^ z * g ^ r = V) (H : Scale h v D)
    (ha : HasLimit v (D * (h.diff D / D)) (-a))
    (hb : HasLimit v (D * (h.diff W / W)) (-a))
    (hc : HasLimit v (D * (h.diff V / V)) (-c))
    (hk : HasLimit v (t ^ i * s ^ o * g ^ w * k) K) (hk' : K ≠ 0)
    (hx : HasLimit v (t ^ I * s ^ O * g ^ U * x) X)
    (hp : HasLimit v (W * p) P) (hY : HasLimit v (V * Y) T) :
    Chart v t s (wt i I d l y) (wt o O e m z) (shift g (wt w U j n r) (jet h x p Y u))
      (amplitudes u K X P T a c) := by
  have ip := jet3 ht hs hg hD hW H ha hb hp
  have iy := jet3 ht hs hg hD hV H ha hc hY
  refine ⟨H.place, ht, hs, ht', hs', fun idx => ?_⟩
  match idx with
  | 0 => simp only [mul_assoc] at hk; exact hk
  | 1 =>
    have hi := hk.inv H.place hk'
    change HasLimit v (t ^ (-i) * (s ^ (-o) * (g ^ (-w) * k⁻¹))) K⁻¹
    simpa only [mul_inv, zpow_neg, mul_assoc] using hi
  | 2 | 3 => simp [cap, shift, wt, jet, amplitudes, HasLimit]
  | 4 => simp only [mul_assoc] at hx; exact hx
  | 5 => exact ip 0
  | 6 => exact ip 1
  | 7 => exact ip 2
  | 8 => exact ip 3
  | 9 => exact ip 4
  | 10 => exact ip 5
  | 11 => exact ip 6
  | 12 => exact iy 0
  | 13 => exact iy 1
  | 14 => exact iy 2
  | 15 => exact iy 3
  | 16 => exact iy 4
  | 17 => exact iy 5
  | 18 => exact iy 6
  | 19 | 20 | 21 | 22 | 23 | 24 => simp [cap, shift, jet, amplitudes, HasLimit]
  | idx + 25 =>
    have hi : ¬idx + 25 < 19 := by omega
    simp only [shift, cap, hi, ↓reduceIte, zpow_zero, one_mul]
    exact limit_const v (u (idx + 25))

end QS.PressurePlace.Face
