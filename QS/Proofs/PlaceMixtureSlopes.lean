module

public import QS.Proofs.PlaceMixtureLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Principal parts of the differential expression `diffPart`, with the constant term retained.
The second comparison uses the unscaled derivative D. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open PressurePlace.Spin
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y y : F} {h : Curve F k}
  {j t n r g X P U A B W c d : ℂ}

def rate (r X P : ℂ) := -(P-(1+r)*X)/(r*X)
def diffPart (h : Curve F k) (x p : F) (n r V : ℂ) :=
  k^2*(p-x)-algebraMap ℂ F r*(k^2*x) - algebraMap ℂ F (V/2)*h.diff (param n k x)

def signPart (n j : ℂ) (k x : F) :=
  k^2*x - algebraMap ℂ F (j*n)*(k^2 - param n k x / 2)

theorem deriv_small (m : Motion h n x p Y) (hv : IsPlace v) (hk : 1 < v k)
    (hp : v (p-x) ≤ 1) (hy : HasLimit v y c) : HasLimit v (h.diff y) 0 := by
  have he := (E_le h hv (inv_ne_zero m.nk) (limit_zero.mp (limit_inv_pole hk))
    (y-algebraMap ℂ F c)).trans_lt hy
  have hn : p-x ≠ 0 := by
    intro ht
    exact h.diff_k_ne (by rw [m.speed,ht,mul_zero])
  have hh := mul_small hp he
  rw [E,h.diff_sub,h.diff_const,sub_zero,h.diff_inv _ m.nk,m.speed] at hh
  apply limit_zero.mpr
  rw [← v.map_neg]
  convert hh using 2
  field_simp [m.nk]
  <;> ring

namespace Jets

variable (l : Jets v k x p Y j t n r X P U A B W)
  (m : Motion h n x p Y) (hv : IsPlace v) (hk : 1 < v k)

include l m hv hk

theorem kL : HasLimit v (k*(p-x) - algebraMap ℂ F (j*n*r)*k) (j*t*(P-X)) := by
  have hh := (err (inv_ne_zero m.nk)).mpr
    (show v (p-x-algebraMap ℂ F (j*n*r)-algebraMap ℂ F (j*t*(P-X))*k⁻¹) < v k⁻¹ by
      have fr := (squareStep hv (inv_ne_zero m.nk) (limit_zero.mp (limit_inv_pole hk))).two h
      have hx := l.speed
      rw [Rep,vec,mul_zero,add_zero,← sub_sub,← sub_sub] at hx
      have hu : v (k⁻¹^2) < v k⁻¹ := fr.uf.resolve_left fr.nz
      have h₁ := v.map_add_lt (hx.trans hu)
        (smaller (hv.const_le (j*t^2/n*(B-A))) hu)
      rwa [sub_add_cancel] at h₁)
  convert hh using 1
  field_simp [m.nk]
  <;> ring

theorem df (hj : j^2 = -1) :
    HasLimit v (h.diff (param n k x) - algebraMap ℂ F (principal n t X*(j*n*r))*k)
      (principal n t X*(j*t*(P-X))) := by
  have fr := (squareStep hv (inv_ne_zero m.nk) (limit_zero.mp (limit_inv_pole hk))).two h
  have hd := deriv_small m hv hk ((l.speed.limit fr).reg hv) (l.coord fr hj m.nn)
  rw [h.diff_sub,h.diff_mul,h.diff_const,zero_mul,zero_add,m.speed] at hd
  have hh := hd.add ((limit_const v (principal n t X)).mul (l.kL m hv hk) hv)
  rw [zero_add] at hh
  convert hh using 1
  rw [map_mul]
  ring

theorem part (hj : j^2 = -1) (nr : r ≠ 0) (nx : X ≠ 0) (ht : t^2 = g) :
    HasLimit v (diffPart h x p n r (rate r X P))
      (j*(g/n*(B-(1+r)*A+rate r X P*X*(P-X)))) := by
  have hn := m.nn
  have hp := l.speed.polar (y := k^2*(p-x)) m.nk (by field_simp [m.nk]) rfl rfl rfl
  have hx := l.tilt.polar (y := k^2*x) m.nk (by field_simp [m.nk]) rfl rfl rfl
  have hh := (hp.sub ((limit_const v r).mul hx hv)).sub
    ((limit_const v (rate r X P/2)).mul (l.df m hv hk hj) hv)
  have he : j*t*(P-X) = r*(j*t*X) + rate r X P/2 * (principal n t X*(j*n*r)) := by
    unfold rate principal
    field_simp
    <;> ring
  convert hh using 1
  · rw [he,map_add,map_mul (algebraMap ℂ F) r,map_mul (algebraMap ℂ F) (rate r X P/2),
      map_mul (algebraMap ℂ F) (j*n) r]
    unfold diffPart
    ring
  rw [← ht]
  unfold principal
  ring

theorem sign (hj : j^2 = -1) : v (signPart n j k x) ≤ 1 := by
  have fr := (squareStep hv (inv_ne_zero m.nk) (limit_zero.mp (limit_inv_pole hk))).two h
  have hx := l.tilt.polar (y := k^2*x) m.nk (by field_simp [m.nk]) rfl rfl rfl
  have hg := (hx.add ((limit_const v (j*n/2)).mul (l.coord fr hj m.nn) hv)).reg hv
  have he : j*t*X = -(j*n/2)*principal n t X := by
    unfold principal
    field_simp [m.nn]
    <;> ring
  convert hg using 2
  rw [he,map_mul (algebraMap ℂ F) (-(j*n/2)),map_neg,map_div₀,map_ofNat]
  unfold signPart
  ring

end Jets
end
end QS.PressurePlace.LiftJet.Spin
