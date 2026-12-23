module

public import QS.Lib.ParticularPlaceDecay

public section

namespace QS.PressurePlace.Face

open Rows
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k r s g p q x : F} {h : Curve F k}
  {v : Valuation F ℤᵐ⁰} {a b d X K Q : ℂ} {E : ℤ}

theorem polar_chart (c : ℕ → ℂ) (J : ℂ) (hr : r ≠ 0) (hs : s ≠ 0) (hg : g ≠ 0)
    (hr' : v r < 1) (hs' : v s < 1) (l : Scale h v (r * s * g))
    (hl : HasLimit v ((r * s * g) * (h.diff (r * s * g) / (r * s * g))) (-d))
    (ha : HasLimit v ((r * s * g) * (h.diff r / r)) (-a))
    (hb : HasLimit v ((r * s * g) * (h.diff (r⁻¹ * s ^ E * g⁻¹) / (r⁻¹ * s ^ E * g⁻¹))) (-b))
    (hk : HasLimit v k K) (hK : K ≠ 0) (hx : HasLimit v x X)
    (hp : HasLimit v (r * p) 1) (hq : HasLimit v (r⁻¹ * s ^ E * g⁻¹ * q) Q) :
    Chart v r s wr (poleWeight 0 E)
      (shift g wg (putSign (algebraMap ℂ F J) (jet h x p q c)))
      (putSign J (polarValue c K X Q d a b)) := by
  have ip := polar_p hr hs hg l hl ha hp
  have iq := polar_q hr hs hg l hl hb hq
  refine ⟨l.place, hr, hs, hr', hs', fun i => ?_⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 =>
    simp [cap, wr, wg, poleWeight, shift, putSign, jet, polarValue]
    first | exact hk | exact hk.inv l.place hK | exact hx | exact limit_const v _
  | 5 => exact ip 0
  | 6 => exact ip 1
  | 7 => exact ip 2
  | 8 => exact ip 3
  | 9 => exact ip 4
  | 10 => exact ip 5
  | 11 => exact ip 6
  | 12 =>
    simp [cap, wr, wg, poleWeight, shift, putSign, jet, polarValue, ← mul_assoc]
    exact hq
  | 13 => exact iq 1
  | 14 => exact iq 2
  | 15 => exact iq 3
  | 16 => exact iq 4
  | 17 => exact iq 5
  | 18 => exact iq 6
  | 19 | 20 | 21 | 22 | 23 | 24 => simp [cap, shift, putSign, jet, polarValue, HasLimit]
  | i + 25 =>
    have hi : ¬i + 25 < 19 := by omega
    simp only [cap, shift, hi, ↓reduceIte, zpow_zero, one_mul, putSign, show i + 25 ≠ 19 by omega]
    exact limit_const v (c (i + 25))

end QS.PressurePlace.Face
