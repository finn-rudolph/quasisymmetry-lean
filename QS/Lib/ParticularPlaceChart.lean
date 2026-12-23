module

public import QS.Lib.ParticularPlaceJet
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace.Face

open Rows
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k t s x p T : F} {h : Curve F k}
    {v : Valuation F ℤᵐ⁰} {κ K d D y Y : ℤ} {a b k₀ X P A : ℂ}

theorem flat_eq : flat = weight 0 0 0 := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
  | _ + 19 => rfl

theorem chart (c : ℕ → ℂ) (ht : t ≠ 0) (hs : s ≠ 0) (ht' : v t < 1) (hs' : v s < 1)
    (l : Scale h v (t ^ d * s ^ D))
    (ha : HasLimit v ((t ^ d * s ^ D) * (h.diff (t ^ d * s ^ D) / (t ^ d * s ^ D))) (-a))
    (hb : HasLimit v ((t ^ d * s ^ D) * (h.diff (t ^ y * s ^ Y) / (t ^ y * s ^ Y))) (-b))
    (hk : HasLimit v ((t ^ κ * s ^ K) * k) k₀) (hk' : k₀ ≠ 0)
    (hx : HasLimit v ((t ^ d * s ^ D) * x) X) (hp : HasLimit v ((t ^ d * s ^ D) * p) P)
    (hy : HasLimit v ((t ^ y * s ^ Y) * T) A) :
    Chart v t s (weight κ d y) (weight K D Y) (jet h x p T c) (amplitudes c k₀ X P A a b) := by
  have ip := jet_limit ht hs l ha ha hp
  have iy := jet_limit ht hs l ha hb hy
  refine ⟨l.place, ht, hs, ht', hs', fun i => ?_⟩
  match i with
  | 0 => rw [← mul_assoc]; exact hk
  | 1 =>
    have hi := hk.inv l.place hk'
    change HasLimit v (t ^ (-κ) * (s ^ (-K) * k⁻¹)) k₀⁻¹
    simpa only [mul_inv, zpow_neg, mul_assoc] using hi
  | 2 | 3 => simpa [cap, weight, jet, amplitudes] using (limit_const v _)
  | 4 => rw [← mul_assoc]; exact hx
  | 5 => rw [← mul_assoc]; exact hp
  | 6 =>
    have e := ip 1
    simp only [cap, weight, amplitudes, jet, show 6 < 19 by decide, ↓reduceIte]
    ring_nf at e ⊢
    exact e
  | 7 =>
    have e := ip 2
    simp only [cap, weight, amplitudes, jet, show 7 < 19 by decide, ↓reduceIte]
    ring_nf at e ⊢
    exact e
  | 8 =>
    have e := ip 3
    simp only [cap, weight, amplitudes, jet, show 8 < 19 by decide, ↓reduceIte]
    ring_nf at e ⊢
    exact e
  | 9 =>
    have e := ip 4
    simp only [cap, weight, amplitudes, jet, show 9 < 19 by decide, ↓reduceIte]
    ring_nf at e ⊢
    exact e
  | 10 =>
    have e := ip 5
    simp only [cap, weight, amplitudes, jet, show 10 < 19 by decide, ↓reduceIte]
    ring_nf at e ⊢
    exact e
  | 11 =>
    have e := ip 6
    simp only [cap, weight, amplitudes, jet, show 11 < 19 by decide, ↓reduceIte]
    ring_nf at e ⊢
    exact e
  | 12 => rw [← mul_assoc]; exact hy
  | 13 =>
    have e := iy 1
    simp only [cap, weight, amplitudes, jet, show 13 < 19 by decide, ↓reduceIte]
    ring_nf at e ⊢
    exact e
  | 14 =>
    have e := iy 2
    simp only [cap, weight, amplitudes, jet, show 14 < 19 by decide, ↓reduceIte]
    ring_nf at e ⊢
    exact e
  | 15 =>
    have e := iy 3
    simp only [cap, weight, amplitudes, jet, show 15 < 19 by decide, ↓reduceIte]
    ring_nf at e ⊢
    exact e
  | 16 =>
    have e := iy 4
    simp only [cap, weight, amplitudes, jet, show 16 < 19 by decide, ↓reduceIte]
    ring_nf at e ⊢
    exact e
  | 17 =>
    have e := iy 5
    simp only [cap, weight, amplitudes, jet, show 17 < 19 by decide, ↓reduceIte]
    ring_nf at e ⊢
    exact e
  | 18 =>
    have e := iy 6
    simp only [cap, weight, amplitudes, jet, show 18 < 19 by decide, ↓reduceIte]
    ring_nf at e ⊢
    exact e
  | 19 | 20 | 21 | 22 | 23 | 24 => simp [jet, amplitudes, HasLimit]
  | i + 25 =>
    have hi : ¬ i + 25 < 19 := by omega
    simp only [cap, hi, ↓reduceIte, zpow_zero, one_mul]
    exact limit_const v (c (i + 25))

end QS.PressurePlace.Face
