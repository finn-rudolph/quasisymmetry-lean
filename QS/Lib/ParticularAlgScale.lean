module

public import QS.Lib.ParticularAlgFading
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries Joint Speed Tilt

noncomputable section

variable {V : ValuationSubring Germ} {k x p T j g n i b pp d f H y : Germ}
  {A : Subalgebra ℂ Germ} {δ : Derivation ℂ Germ Germ}

namespace Cone

variable (h : Cone V k x p T j g)
  (r : Forced k n x p T i b pp d f H)
  (hr : Read (cone k x p T g) V (p/y) 0) (hs : Read (cone k x p T g) V (x/y) 0)
  (hb : Read (cone k x p T g) V (beta p T/y) (-j))

include h r hr hs hb

theorem impossible (ha : IsAlgebraic (extended k x) p) : False := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  let e := relative y
  have hn := r.hm
  have hk := inv_mem (self_mem k)
  have h₁ := h.base (mul_mem (neg_mem (pow_mem hk 4)) (pow_mem hn 2))
  have h₂ := h.base (mul_mem (mul_mem (ofNat_mem (alg k) 2) (pow_mem hk 2)) hn)
  have h₃ := h.base (pow_mem hn 2)
  have h₄ := ((h₁.mul h.c).add (h₂.mul h.t)).add (h₃.mul h.c)
  have hl : Read (cone k x p T g) V (e x*x⁻¹) 0 := by
    have he : e x*x⁻¹ = x/y +
        ((-k⁻¹^4*n^2*p⁻¹+2*k⁻¹^2*n*(T*p⁻¹))+n^2*p⁻¹)*(p/y)*x⁻¹ := by
      rw [show e x = _ from relative_apply _ _,r.DX,W]
      have := h.pole.x_ne
      have := h.pn
      rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
      field_simp
    rw [he]
    simpa only [mul_zero,add_zero] using hs.add ((h₄.mul hr).mul h.l)
  have hd := (r.forced_rates r.rH.fixed.D r.G).components
  have hu : Read (cone k x p T g) V (e p*p⁻¹) 1 := by
    have he : e p*p⁻¹ = (p/y-x/y)*((-(k^2)/2)/(2*norm p T)) - beta p T/y*(T*p⁻¹) := by
      rw [show e p = _ from relative_apply _ _,hd.1,alpha]
      have := h.pn
      simp only [div_eq_mul_inv]
      field_simp
    have hc := h.base (div_mem (div_mem (neg_mem (pow_mem (self_mem k) 2)) (ofNat_mem _ 2))
      (mul_mem (ofNat_mem _ 2) r.hG))
    rw [he]
    have hw := ((hr.sub hs).mul hc).sub (hb.mul h.t)
    rwa [sub_zero,zero_mul,show 0 - (-j)*(-j) = (1:Germ) by linear_combination -h.sign.sq] at hw
  have ht : Read (cone k x p T g) V (e (T*p⁻¹)) 0 := by
    have he : e (T*p⁻¹) = norm p T*p⁻¹^2*(beta p T/y) := by
      rw [e.leibniz,e.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul]
      rw [show e T = _ from relative_apply _ _,show e p = _ from relative_apply _ _,hd.1,hd.2]
      have := h.pn
      simp only [div_eq_mul_inv]
      unfold Tilt.norm
      field_simp
      ring
    rw [he]
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] using
      ((h.base r.hG).mul (h.c.pow 2)).mul hb
  have hbase (a : Germ) (ha : a ∈ alg k) : Read (cone k x p T g) V (e a) 0 := by
    obtain ⟨u,hu,he⟩ := EndPoint.base_rate r ha
    rw [show e a = _ from relative_apply _ _,he,mul_div_right_comm,sub_div]
    simpa only [sub_zero,zero_mul] using (hr.sub hs).mul (h.base hu)
  have f := h.fading (inv_mul_cancel_right₀ h.pole.x_ne (e x)).symm
    (inv_mul_cancel_right₀ h.pn (e p)).symm hl hu ht hbase
  exact f.transcendental h.pole h.pn (inv_mul_cancel_right₀ h.pole.x_ne (e x)).symm
    (inv_mul_cancel_right₀ h.pn (e p)).symm (f.residue hl.mem (by simpa using hl.near.diff))
    (f.residue hu.mem (by simpa using hu.near.diff)) ha

end Cone

end

end QS.ParticularAlg.Signed
