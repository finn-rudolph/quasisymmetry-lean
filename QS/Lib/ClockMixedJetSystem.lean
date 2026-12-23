module

public import QS.Lib.ClockMixedJetScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Normalized system through order six. The geometric sum for U
makes the free middle Laurent coefficient disappear exactly. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open Polynomial (C X)

noncomputable section

open Cert

variable {s : Scaled} {j : JetData} {r : State} {a b : ℂ}

theorem State.unit (hz : r.z.coeff 0 = 1) : Agree 7 (r.U*r.z) 1 := by
  have hd : X ∣ 1-r.z := Polynomial.X_dvd_iff.mpr (by simp [hz])
  have he := geom_sum_mul (1-r.z) 7
  rw [Agree,State.U,show (∑ i ∈ Finset.range 7, (1-r.z)^i)*r.z-1 = -((1-r.z)^7) by
    linear_combination -he]
  exact dvd_neg.mpr (pow_dvd_pow_of_dvd hd _)

theorem descend {p : Polynomial ℂ} {c : ℂ} (hc : c ≠ 0) (h : X^7 ∣ C c*p) : X^7 ∣ p := by
  rw [Polynomial.X_pow_dvd_iff] at *
  intro i hi
  specialize h i hi
  rw [Polynomial.coeff_C_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc

namespace Scales

variable (h : Scales s j r)
include h

theorem packed {d : ℕ} {l : CPoly} (ht : l.all (test d) = true)
    (hv : X^7 ∣ row d j.h (s.slots j) l) (a b : ℂ) :
    X^7 ∣ readRow (r.slot (input s a b) s.I₄) (codes d l) := by
  have ha := h.toSpin.read (h.slot a b) (by
    norm_num [State.slot,input,Scaled.profile]) ht
  rw [← ha]
  apply dvd_mul_of_dvd_right
  have he : row d (raw s j 39) (raw s j) l = row d j.h (s.slots j) l := by
    -- Slot 39 supplies the separate power of h, outside the product.
    have prod_eq (m : ℕ) : (∏ i ∈ Finset.range 39, raw s j i ^ digit m i) =
        ∏ i ∈ Finset.range 39, s.slots j i ^ digit m i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [raw, ite_eq_right (Finset.mem_range.mp hi).ne]
    have last : raw s j 39 = j.h := rfl
    simp only [row, last, prod_eq]
  rwa [he]

theorem fourth : j.h^4 = C (s.n^4*(s.g⁻¹)^2)*r.h^4 := by
  rw [h.invK,mul_pow,← map_pow,← h.spin]
  simp only [div_eq_mul_inv,mul_pow,inv_pow,← pow_mul]

theorem ric (a b : ℂ) :
    j.ric s.base = C (-(s.n^2))*r.ric (input s a b) := by
  rw [JetData.ric,h.x,flow_aux,mul_pow,← map_pow,h.fourth,h.y,h.invK]
  have h₁ : Complex.I*s.n*(-Complex.I*s.n) = s.n^2 := by
    linear_combination -s.n^2 * Complex.I_sq
  have h₂ : (-Complex.I*s.n)^2 = -s.n^2 := by
    linear_combination s.n^2 * Complex.I_sq
  have h₃ : C (2*s.n)*(C s.t*r.y)*(C (s.n/s.t)*r.h) = C (2*s.n^2)*r.y*r.h := by
    have hu : 2*s.n*s.t*(s.n/s.t) = 2*s.n^2 := by
      have := h.nt
      field_simp
    rw [← hu,map_mul _ (2*s.n*s.t),map_mul _ (2*s.n)]
    ring
  change _ - (_ + C s.n^2 * _ + C (2*s.n) * _ * _) = _
  rw [h₁,h₂,h₃,State.ric]
  simp only [input,map_neg,map_mul,map_pow,map_ofNat]
  ring

theorem link : j.link s.base = C (Complex.I*s.n*(s.n/s.t))*r.link := by
  rw [JetData.link,h.z,h.P,flow_aux,State.link]
  change _ + _ - C (Complex.I*s.n)*_ = _
  rw [map_mul _ (Complex.I*s.n)]
  ring

theorem rel (a b : ℂ) : s.relation j a b = C ((s.n/s.t)^2)*
    (r.body (input s a b)-r.z^2*s.H a b) := by
  have hp : (j.p*j.h)^2 = -C (s.n^4*s.g⁻¹)*(r.p*r.h)^2 := by
    rw [h.p,h.invK,mul_mul_mul_comm,mul_pow,← map_mul,← map_pow,← map_neg]
    have he : (Complex.I*s.n*(s.n/s.t))^2 = -(s.n^4*s.g⁻¹) := by
      rw [← h.spin,div_eq_mul_inv,← inv_pow,mul_pow,mul_pow,Complex.I_sq]
      ring
    rw [he]
  have hx : j.x^2*C s.n⁻¹^2 = -r.x^2 := by
    have he : (-Complex.I*s.n*s.n⁻¹)^2 = -1 := by
      rw [mul_assoc,mul_inv_cancel₀ h.nn,mul_one,neg_sq,Complex.I_sq]
    rw [h.x,mul_pow,mul_right_comm,← mul_pow,← map_mul,← map_pow,he,map_neg,map_one,neg_one_mul]
  have hg : C ((s.n/s.t)^2)*C s.g = C s.n^2 := by
    rw [← map_mul,← h.spin,← mul_pow,div_mul_cancel₀ _ h.nt,map_pow]
  rw [Scaled.relation,hp,hx,h.fourth,h.z,h.y,mul_pow (C s.t),← map_pow C s.t,h.spin,
    mul_pow (C (s.n/s.t)),← map_pow C (s.n/s.t),State.body]
  simp only [input]
  rw [← hg]
  ring

theorem system (hc : Scaled.Check s j a b 6) (st : Start (input s a b) r) :
    System (input s a b) s.I₄ r := by
  have hh := hc.H
  rw [h.rel] at hh
  have hd : Agree 7 (r.body (input s a b)) (r.z^2*s.H a b) :=
    descend (pow_ne_zero _ (div_ne_zero h.nn h.nt)) hh
  have he : Agree 7 (r.H (input s a b)) (s.H a b) := by
    have hu := (Agree.refl 7 (r.U^2)).mul hd
    rw [← mul_assoc,← mul_pow] at hu
    refine hu.trans ?_
    simpa only [one_pow,one_mul] using
      ((State.unit st.z.1).pow 2).mul (Agree.refl 7 (s.H a b))
  refine ⟨st,descend (neg_ne_zero.mpr (pow_ne_zero 2 h.nn)) (by rw [← h.ric]; exact hc.ric),
    descend (mul_ne_zero (mul_ne_zero Complex.I_ne_zero h.nn) (div_ne_zero h.nn h.nt))
      (by rw [← h.link]; exact hc.link),
    h.packed testQ hc.Q _ _,h.packed testC hc.C₃ _ _,h.packed testM hc.M _ _,?_,?_,?_,?_⟩
  all_goals
    refine (he.at_lt (by decide)).trans ?_
    simp only [Scaled.H,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      Polynomial.coeff_X,Polynomial.coeff_C]
    norm_num
  all_goals rfl

end Scales

end
end QS.ClockCurve.Curve.Mixed.Jet
