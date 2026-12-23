module

public import QS.Proofs.PlaceMixtureEndpoint
public import QS.Proofs.PlaceMixtureUniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Regularity of Df at finite curvature. At a zero either the signed error is O(K), or the norm
identity controls Df directly. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open PressurePlace.Spin Rows Cert Face
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j n r g l a μ β : ℂ}

theorem param_eq (nn : n ≠ 0) (k x : F) (nk : k ≠ 0) :
    param n k x = k^2 + k^2*x^2*algebraMap ℂ F ((n^2)⁻¹) + (k^2)⁻¹ := by
  have hn : algebraMap ℂ F n ≠ 0 := by simpa using nn
  unfold param Fast.coord
  simp only [map_pow,map_one,map_inv₀,map_div₀,map_ofNat]
  field_simp
  <;> ring

theorem param_deriv (m : Motion h n x p Y) :
    algebraMap ℂ F n ^ 2 * h.diff (param n k x) =
      2 * (k^2*p) * (algebraMap ℂ F n^2+x^2) -
      2 * algebraMap ℂ F n^2 * p / k^2 + 4 * algebraMap ℂ F n * x * Y := by
  have nk := m.nk
  have hn : algebraMap ℂ F n ≠ 0 := by simpa using m.nn
  rw [param_eq m.nn k x nk]
  simp only [h.diff_add,h.diff_mul,h.diff_const,h.diff_inv _ (pow_ne_zero 2 nk),
    h.diff_sq,m.speed,m.tilt]
  simp only [map_inv₀,map_pow]
  field_simp
  <;> ring

theorem param_split (m : Motion h n x p Y) (hj : j^2 = -1) :
    let s := x - algebraMap ℂ F (j*n) / k^2
    let q := p - algebraMap ℂ F j * Y
    algebraMap ℂ F n ^ 2 * h.diff (param n k x) =
      2 * (k^2*p) * (algebraMap ℂ F n^2+s^2) +
      4 * algebraMap ℂ F n * algebraMap ℂ F j * s * q - 4 * algebraMap ℂ F n^2 * (q/k^2) := by
  have hJ : algebraMap ℂ F j ^ 2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
  rw [param_deriv m]
  simp only [map_mul]
  field_simp [m.nk]
  <;> ring_nf
  <;> rw [show algebraMap ℂ F j ^ 3 = -algebraMap ℂ F j by rw [pow_succ,hJ,neg_one_mul],hJ]
  <;> ring

theorem bounded_deriv (f : FiniteData n k x p Y)
    (hv : IsPlace v) (hk : v k ≤ 1) : v (k^2*p) ≤ 1 := by
  rcases hk.eq_or_lt with he|he
  · exact reg_mul (reg_pow hk 2) (f.unit hv he).2.1
  obtain ⟨j,_,_,_,_,hq,_⟩ := f.zero hv he
  have h₁ := reg_mul (reg_pow hk 2) hq.le
  rw [mul_sub] at h₁
  have h₂ := reg_mul (hv.const_le j) (f.regular hv hk).2.1
  rw [mul_left_comm (algebraMap ℂ F j)] at h₂
  simpa using v.map_add_le h₁ h₂

theorem endpoint (m : Motion h (e 2) x p Y) (hi : e 2*e 3 = 1)
    (hQ : eval (jet h x p Y e) rowQ = 0)
    (hv : IsPlace v) (hk : v k < 1) (hj : j^2 = -1)
    (hx : HasLimit v (k^2*x) (j*e 2)) (hq : v (p-algebraMap ℂ F j*Y) < 1)
    (hg : v (p^2+Y^2) = v (k^2)) :
    v (p-algebraMap ℂ F j*Y) ≤ v (k^2) := by
  let R := (p+algebraMap ℂ F j*Y)/2
  let q := (p-algebraMap ℂ F j*Y)/2
  have hvq : v q = v (p-algebraMap ℂ F j*Y) := by unfold q; rw [map_div₀,hv.two,div_one]
  have hJ : algebraMap ℂ F j ^ 2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
  have hr : v (R*q) = v (k^2) := by
    rw [show R*q = (p^2+Y^2)/2^2 by
      unfold R q
      linear_combination -(Y^2/4)*hJ,map_div₀,map_pow,hv.two,one_pow,div_one,hg]
  rw [← hvq]
  by_contra! h
  have hr₀ : v R < 1 := by
    by_contra! he
    rw [← hr,map_mul] at h
    exact h.not_ge (le_mul_of_one_le_left zero_le he)
  exact sharp_exclusion m hi hQ hv hk hj hx
    (R := R) (q := q) (by unfold R q; ring) (by unfold q; ring)
    hr₀ (hvq.trans_lt hq) hr

theorem norm_bound (m : Motion h n x p Y) (f : FiniteData n k x p Y)
    (R : Relations n r g l a μ β k x p Y) (hv : IsPlace v) (hk : v k < 1)
    (hl : l ≠ 0) (hg : v (p^2+Y^2) ≤ v (k^2)) : v (h.diff (param n k x)) ≤ 1 := by
  have nk := pow_ne_zero 2 m.nk
  have hp := bounded_deriv f hv hk.le
  have hz := v.map_sub_le hp (f.regular hv hk.le).1
  rw [← mul_sub,← m.log_k] at hz
  have sc := h.scale hv nk (sq_zero hk) m.nk ((ord_pos m.nk).mpr hk).ne' hz
  have aux {y : F} (hy : v y ≤ v (k^2)) : v (h.diff y) ≤ 1 := by
    have hh := (sc.bound y).trans hy
    rw [map_mul] at hh
    exact (mul_le_iff_le_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr nk))).mp hh
  have hg' := aux hg
  rw [R.G] at hg'
  simp only [h.diff_add,h.diff_mul,h.diff_const,zero_mul,zero_add,add_zero] at hg'
  have he := v.map_sub_le hg' (reg_mul (hv.const_le g) (aux (le_refl (v (k^2)))))
  rw [add_sub_cancel_left,map_mul,hv.const_eq hl,one_mul] at he
  exact he

theorem derivative_reg (m : Motion h (e 2) x p Y) (f : FiniteData (e 2) k x p Y)
    (R : Relations (e 2) r g l a μ β k x p Y) (hi : e 2*e 3 = 1)
    (hQ : eval (jet h x p Y e) rowQ = 0) (ng : g ≠ 0)
    (hv : IsPlace v) (hk : v k ≤ 1) : v (h.diff (param (e 2) k x)) ≤ 1 := by
  have hn := hv.const_le (e 2)
  have hp := bounded_deriv f hv hk
  have aux (hh : v (algebraMap ℂ F (e 2)^2*h.diff (param (e 2) k x)) ≤ 1) :
      v (h.diff (param (e 2) k x)) ≤ 1 := by
    rwa [map_mul,map_pow,hv.const_eq m.nn,one_pow,one_mul] at hh
  rcases hk.eq_or_lt with hu|hu
  · obtain ⟨hx,hy,hz⟩ := f.unit hv hu
    apply aux
    rw [param_deriv m]
    exact v.map_add_le (v.map_sub_le
      (reg_mul (reg_mul (hv.num 2) hp) (v.map_add_le (reg_pow hn 2) (reg_pow hx 2)))
      (reg_div_unit_or_pole (reg_mul (reg_mul (hv.num 2) (reg_pow hn 2)) hy)
        (by rw [map_pow,hu,one_pow])))
      (reg_mul (reg_mul (reg_mul (hv.num 4) hn) hx) hz)
  obtain ⟨j,b,hj,hx,hs,hq,_,_,h₀,h₁⟩ := f.zero hv hu
  have result (hh : v (p-algebraMap ℂ F j*Y) ≤ v (k^2)) : v (h.diff (param (e 2) k x)) ≤ 1 := by
    have hd : v ((p-algebraMap ℂ F j*Y)/k^2) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero _ m.nk)))).mpr hh
    apply aux
    rw [param_split m hj]
    exact v.map_sub_le (v.map_add_le
      (reg_mul (reg_mul (hv.num 2) hp) (v.map_add_le (reg_pow hn 2) (reg_pow hs 2)))
      (reg_mul (reg_mul (reg_mul (reg_mul (hv.num 4) hn) (hv.const_le j)) hs) hq.le))
      (reg_mul (reg_mul (hv.num 4) (reg_pow hn 2)) hd)
  by_cases hb : b = 0
  · have hg := (h₀ hb).2.2
    by_cases hl : l = 0
    · have hG := R.G
      rw [hl,map_zero,zero_mul,add_zero] at hG
      have hh := (limit_zero.mpr (hg.trans_lt (sq_zero hu))).sub
        ((limit_const v g).mul (limit_zero.mpr (sq_zero hu)) hv)
      rw [hG,add_sub_cancel_left,mul_zero,sub_zero] at hh
      have hμ := (limit_const v μ).unique hh hv
      apply result
      apply endpoint m hi hQ hv hu hj hx hq
      rw [hG,hμ,map_zero,add_zero,map_mul,hv.const_eq ng,one_mul]
    exact norm_bound m f R hv hu hl hg
  exact result (h₁ hb)

end
end QS.PressurePlace.LiftJet.Spin
