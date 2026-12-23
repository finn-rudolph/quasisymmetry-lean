module

public import QS.Lib.ParticularPlacePolarTest
public import QS.Lib.ParticularPlaceSigned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t : F} {c : ℕ → ℂ}

open Face Rows Cert

theorem signed_unit (hv : IsPlace v) (hj : J ^ 2 = -1)
    (hp : HasLimit v (t * p) 1) (hy : HasLimit v (t * Y) (-J)) :
    HasLimit v (t * (p + algebraMap ℂ F J * Y)) 2 := by
  rw [mul_add, mul_left_comm t (algebraMap ℂ F J)]
  have he := hp.add ((limit_const v J).mul hy hv)
  rwa [show 1 + J * -J = 2 by linear_combination -hj] at he

theorem signed_norm (ht : t ≠ 0) (hj : J ^ 2 = -1) (p Y : F) :
    p ^ 2 + Y ^ 2 =
    t * (p + algebraMap ℂ F J * Y) * (t⁻¹ * (p - algebraMap ℂ F J * Y)) := by
  rw [norm_factor hj, mul_mul_mul_comm, mul_inv_cancel₀ ht, one_mul]

theorem Motion.polar_false (m : Motion h n x p Y) (hv : IsPlace v)
    (hk : v k = 1) (hx : v x ≤ 1) (hp : 1 < v p) (hj : J ^ 2 = -1)
    (hy : HasLimit v (p⁻¹ * Y) (-J)) (hg : v (p ^ 2 + Y ^ 2) ≤ 1)
    (hc : CIdentity h c x p Y) (hm : eval (jet h x p Y c) rowM = 0) : False := by
  have hu := signed_unit hv hj (limit_inv_mul v (pole_ne hp)) hy
  rw [signed_norm (inv_ne_zero (pole_ne hp)) hj, inv_inv, map_mul, hu.unit hv (by norm_num),
    one_mul] at hg
  obtain ⟨X, hX⟩ := h.residue hv hx
  obtain ⟨u, K, a, z⟩ := m.polar hv hk hx hp
  have ec := signed_zero sign_C hj hc
  exact z.tie hj hX (z.strong hj hX hg ec) ec (signed_zero sign_M hj hm)

end QS.PressurePlace
