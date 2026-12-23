module

public import QS.Lib.ParticularPlaceNominal
public import QS.Lib.ParticularPlaceResidues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The signed jet with arbitrary rational loss d at a curvature zero.
Take the second scale to be g=k²q to avoid taking roots of k. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {q g : F} {u : ℕ → ℂ} {e : ℤ} {m : ℂ}

open Face Rows

theorem Motion.loss_chart (r : Motion h (u 2) x p Y) (hv : IsPlace v)
    (hk : v k < 1) (hj : J ^ 2 = -1)
    (hx : HasLimit v (k ^ 2 * x) ((m + 1 - e * m) * (J * u 2)))
    (hp : HasLimit v (k ^ 2 * p) ((m + 1) * (J * u 2)))
    (hg : g ≠ 0) (hs : v g < 1) (he : g = k ^ 2 * q) :
    Chart v k g mainW signLoss (putSign (algebraMap ℂ F J) (jet h x p q u))
      (atData e u J m (ord v g / (ord v k : ℂ)) (J * u 2)⁻¹) := by
  let L := e * m * (J * u 2)
  have hl : HasLimit v (k ^ 2 * (h.diff k / k)) L := by
    rw [r.log_k, mul_sub, show L = (m + 1) * (J * u 2) -
      (m + 1 - e * m) * (J * u 2) by unfold L; ring]
    exact hp.sub hx
  have hn := pow_ne_zero 2 r.nk
  have ho := ((ord_pos r.nk).mpr hk).ne'
  have l := h.scale hv hn (sq_zero hk) r.nk ho (hl.reg hv)
  have ht : HasLimit v (k ^ 2 * (h.diff (k ^ 2) / k ^ 2)) (-(-2 * L)) := by
    rw [r.speed_sq, mul_div_cancel₀ _ hn, mul_assoc, neg_mul, neg_neg]
    rw [r.log_k] at hl
    exact (limit_two v).mul hl hv
  have hf := Scale.log_mul hn (inv_ne_zero hg) ht (h.log_inv hg (l.log r.nk ho hl hg))
  apply Chart.sign
  apply chart u r.nk hg hk hs
  · simpa using l
  · simpa using ht
  · rw [show -((ord v g / (ord v k : ℂ) - 2) * L) =
        -(-2 * L) + -(L * (ord v g / (ord v k : ℂ))) by ring]
    simpa using hf
  · simpa using limit_inv_mul v r.nk
  · exact one_ne_zero
  · simpa using hx
  · simpa using hp
  · rw [zpow_ofNat, zpow_neg_one, mul_right_comm, ← he, inv_mul_cancel₀
      (mul_ne_zero (sign_ne hj) r.nn)]
    exact limit_mul_inv v hg

end QS.PressurePlace
