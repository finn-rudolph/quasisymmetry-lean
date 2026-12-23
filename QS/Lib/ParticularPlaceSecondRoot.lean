module

public import QS.Lib.ParticularPlaceSixTest
public import QS.Lib.ParticularPlaceSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {b : ℂ}

open Face Rows Cert

theorem Motion.loss_four (r : Motion h (u 2) x p Y)
    (hc : u 2 * u 3 = 1) (hr : Raw (jet h x p Y u))
    (hv : IsPlace v) (hk : v k < 1) (hj : J ^ 2 = -1) (hb : b ≠ 0) (h1 : b ≠ 1)
    (hz : ZeroData v (u 2) k x p Y (2 * (J * b) - J) (J * b) b) :
    u 35 ^ 2 - 3 * J * u 26 = 0 := by
  have hQ := signed_zero sign_Q hj hr.1
  have hC := signed_zero sign_C32 hj hr.2.1
  have hm := sub_ne_zero.mpr h1
  have hf : b - 1 + 1 ≠ 0 := by rwa [sub_add_cancel]
  have hi : v (k ^ 2 * (p - algebraMap ℂ F J * Y)) ≤ v (k ^ 4) := by
    apply r.loss_bound (u := u) (e := -1) hv hk hj hz (by push_cast; ring)
    intro g d Z hZ hd h4 hg l
    norm_num at h4
    exact second_test hc hj hm hf hZ hd (by linarith)
      (l.interval hg q_zero_ends hQ) (l.interval hg c_zero_ends hC)
  obtain ⟨Z, l⟩ := r.boundary hv hk hj hz 4 hi
  exact four_test hc hj hm hf (l.vanish q_four_bound hQ) (l.vanish c_four_bound hC)

theorem Motion.second (r : Motion h (u 2) x p Y)
    (hc : u 2 * u 3 = 1) (hr : Raw (jet h x p Y u))
    (hv : IsPlace v) (hk : v k < 1) (hj : J ^ 2 = -1) (hb : b ≠ 0) (h1 : b ≠ 1)
    (hz : ZeroData v (u 2) k x p Y (2 * (J * b) - J) (J * b) b)
    (hrl : u 35 ^ 2 - 3 * J * u 26 = 0 → u 26 = 0 ∧ u 35 = 0) :
    False := by
  obtain ⟨hB, hI⟩ := hrl (r.loss_four hc hr hv hk hj hb h1 hz)
  let z := putSign (algebraMap ℂ F J) (jet h x p (p - algebraMap ℂ F J * Y) u)
  have hb' : z 26 = 0 := by change algebraMap ℂ F (u 26) = 0; rw [hB, map_zero]
  have hi' : z 35 = 0 := by change algebraMap ℂ F (u 35) = 0; rw [hI, map_zero]
  have hQ := (eval_cut hb' hi' _).trans (signed_zero sign_Q hj hr.1)
  have hC := (eval_cut hb' hi' _).trans (signed_zero sign_C32 hj hr.2.1)
  have hH := (eval_cut hb' hi' _).trans (signed_zero sign_Q3 hj hr.2.2)
  have hm := sub_ne_zero.mpr h1
  have hf : b - 1 + 1 ≠ 0 := by rwa [sub_add_cancel]
  have hi : v (k ^ 2 * (p - algebraMap ℂ F J * Y)) ≤ v (k ^ 6) := by
    apply r.loss_bound (u := u) (e := -1) hv hk hj hz (by push_cast; ring)
    intro g d Z hZ hd h6 hg l
    norm_num at h6
    exact second_test hc hj hm hf hZ hd h6
      (by rw [← q_six_same]; exact l.interval hg q_six_open hQ)
      (by rw [← c_six_same]; exact l.interval hg c_six_open hC)
  obtain ⟨Z, l⟩ := r.boundary hv hk hj hz 6 hi
  exact six_test hc hj hm hf (l.vanish q_six_bound hQ) (l.vanish c_six_bound hC)
    (l.vanish h_six_bound hH)

end QS.PressurePlace
