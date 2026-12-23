module

public import QS.Proofs.PlaceSpinLiftSpinRegular
import Mathlib.Tactic.LinearCombination

/-! Specialization to the common orbit data. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t X P U : ℂ} {b : Case}

open Pole

theorem finish {d : PressureData} {S : Set ℝ} {s : ℝ} (a : Orbit d S s)
    {w : Valuation (d.germField s) ℤᵐ⁰}
    (hv : IsPlace w) (hk : 1 < w (d.coord s 0)) {r : ℂ}
    (hj : j ^ 2 = -1) (hx : HasLimit w (d.germX s) (j * d.profiles.n))
    (hl : HasLimit w (d.coord s 2 - d.germX s) (j * (d.profiles.n : ℂ) * r))
    (ht : HasLimit w (d.coord s 3 / d.coord s 0) t) (ht0 : t ≠ 0)
    (he : (delta d.profiles : ℂ) =
      1 / 2 + r + j * d.profiles.b 1 1 + (1 + 4 * r) * t ^ 2)
    (hs : r = -1 ∨ r = -2 / 3 ∧ t ^ 2 = -1 ∨ r = -7 / 16 ∧ t ^ 2 = 1 / 32)
    (seven : Data a.curve w (d.germX s) (d.coord s 2) (d.coord s 3)
      (constants d s) j t .seven → False) :
    Hcoef d.profiles = 0 ∧
      (r = -1 ∧ (dCoef d.profiles - 3 * j * d.profiles.b 1 1 + 9 * t ^ 2) *
        (2 * t ^ 2 - 1) + t ^ 2 = 0 ∨ r = -2 / 3 ∧ t ^ 2 = -1) := by
  have l := inputs a hv hk
  unfold delta at he
  rw [Complex.ofReal_sub] at he
  rw [div_eq_inv_mul] at ht
  have mk {c : ℕ → ℂ} (ll : Local a.curve w (d.germX s) (d.coord s 2) (d.coord s 3) c)
      (hc : ∀ i, i < 39 → constants d s i = c i)
      (b : Case) (hr : r = b.speed) (hg : b.g ≠ 0 → b.g*t^2 = -1) :
      Data a.curve w (d.germX s) (d.coord s 2) (d.coord s 3) c j t b := by
    refine ⟨ll,hj,ht0,hg,?_,?_,?_,ht⟩
    · rw [← hc 27 (by decide),← hc 25 (by decide),← hc 26 (by decide),← hr]
      exact (sub_eq_iff_eq_add'.mp he)
    · rw [← hc 2 (by decide)]; exact hx
    · rw [← hc 2 (by decide),← hr]; exact hl
  obtain ⟨c,ll,hn,hc⟩ := extend l
  have hH (h : c 32 = 0) : Hcoef d.profiles = 0 := by
    change constants d s 32 / constants d s 2 = 0
    rw [hc 32 (by decide),h,zero_div]
  rcases hs with hr | ⟨hr,hg⟩ | ⟨hr,hg⟩
  · obtain ⟨hh,hd⟩ := (mk ll hc .full hr (by simp [Case.g])).unit hn
    have hD : coef c = dCoef d.profiles := by
      unfold coef
      rw [← hc 25 (by decide),← hc 27 (by decide),← hc 37 (by decide)]
      rfl
    rw [hD,← hc 26 (by decide)] at hd
    exact ⟨hH hh,.inl ⟨hr,hd⟩⟩
  · have hh := (mk ll hc .slow hr (by norm_num [Case.g,hg])).two_thirds hn
    exact ⟨hH hh,.inr ⟨hr,hg⟩⟩
  · exact (seven (mk l (fun _ _ => rfl) .seven hr (by norm_num [Case.g,hg]))).elim

end
end QS.PressurePlace.LiftJet.Spin
