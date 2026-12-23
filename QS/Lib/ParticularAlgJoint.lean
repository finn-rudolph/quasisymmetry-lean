module

public import QS.Lib.ParticularAlgFlow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A simultaneous pole is impossible on the signed branch where x/p tends to zero and T/p tends
to −j. Only e ≠ 11/4 is used from the list of three slopes e = θ/4. -/

@[expose] public section

namespace QS.ParticularAlg.Joint

open Cert Symbols Speed Tilt TaylorField LaurentSeries

noncomputable section

structure Contact (v : ValuationSubring Germ) (k x p T j e : Germ) : Prop where
  pole : Pole k x v
  sign : Sign j
  fixed : Fixed e
  slope : e+1/4 ≠ 3
  large : 1 < v.valuation p
  small : Near v.valuation (x*p⁻¹) 0
  polar : Near v.valuation (T*p⁻¹) (-j)
  rotation : Near v.valuation (spin p T*p⁻¹) (j*(2*norm p T+e*k^2))

variable {v : ValuationSubring Germ} {k n x p T i b pp d f H j e : Germ}

structure Branch (v : ValuationSubring Germ) (k x p T j : Germ) : Prop where
  pole : Pole k x v
  sign : Sign j
  large : 1 < v.valuation p
  small : Near v.valuation (x*p⁻¹) 0
  polar : Near v.valuation (T*p⁻¹) (-j)
  bound : v.valuation (spin p T*p⁻¹) ≤ 1

namespace Branch

variable (w : Branch v k x p T j)

include w

theorem inverse : Near v.valuation p⁻¹ 0 := by
  apply Near.zero
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ w.large

theorem pn : p ≠ 0 := by have := w.large; rintro rfl; simp at this

theorem radial (r : Forced k n x p T i b pp d f H) : i^2 = H ∧ b = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have h := w.pole
  have hn := h.base r.hm
  have hi := r.ri.fixed.near h
  have hb := r.rb.fixed.near h
  have hh := r.rH.fixed.near h
  have hd := r.rd.fixed.near h
  have hy := (h.base (self_mem k)).pow 2
  have hu := (h.base (inv_mem (self_mem k))).pow 2
  have hg := h.base r.hG
  have h₁ := ((((Near.num 4 _).mul hn).mul hu).mul (Near.refl w.bound)).mul h.inverse
  have h₂ := ((hd.sub (Near.num 3 _)).mul hy).mul w.small
  have h₃ := ((Near.num 4 _).mul ((hi.pow 2).sub hh)).add
    (((Near.num 12 _).mul hb).mul w.polar)
  have h₄ := ((((Near.num 6 _).mul hn).mul hy).mul hb).mul w.inverse
  have h₅ := (((Near.num 12 _).neg.mul hn).mul hb).mul hu
  have h₆ := (((Near.num 4 _).mul hn).mul
    ((((hi.pow 2).sub ((Near.num 3 _).mul hg)).mul hu).sub hd)).mul w.polar
  have h₇ := (h.base r.part).mul w.inverse
  have hz := (h₁.sub h₂).sub (h₄.add (((h₅.add h₆).add h₇).mul h.inverse))
  simp only [mul_zero, zero_add, sub_zero] at hz
  have ht : torque k n p T = 4*n*k⁻¹^2 * spin p T := by
    have h₀ := r.hg
    rw [torque, beta, spin]
    unfold D
    field_simp
  have he : 4*n*k⁻¹^2*(spin p T*p⁻¹)*x⁻¹ - (d-3)*k^2*(x*p⁻¹) -
      (6*n*k^2*b*p⁻¹ + ((-12*n*b*k⁻¹^2 +
        4*n*((i^2-3*norm p T)*k⁻¹^2-d)*(T*p⁻¹) + constantPart k n i pp d f (norm p T)*p⁻¹)*x⁻¹)) =
      4*(i^2-H) + 12*b*(T*p⁻¹) := by
    have hw := ht.symm.trans r.rot
    unfold Speed.slope offset at hw
    have hp := w.pn
    have hx := h.x_ne
    field_simp [r.hk.ne_zero] at hw ⊢
    linear_combination hw
  rw [he] at hz
  have hr : RealConst (i^2-H) :=
    ⟨r.ri.fixed.sq.sub r.rH.fixed, by rw [map_sub, map_pow, r.ri.real, r.rH.real]⟩
  have hr₀ := ((fixed_num 4).mul hr.fixed).add (((fixed_num 12).mul r.rb.fixed).mul
    (show Fixed (-j) from by rw [Fixed, map_neg, show relative 1 j = 0 from w.sign.fixed, neg_zero]))
  have h₈ := h.eq (hr₀.mem k) (zero_mem _) (h₃.symm.trans hz)
  have h₉ : i^2-H = j*(3*b) := by linear_combination h₈/4
  obtain ⟨hl, hr'⟩ := w.sign.separate hr.real (by rw [map_mul, map_ofNat, r.rb.real]) h₉
  exact ⟨sub_eq_zero.mp hl, (mul_eq_zero.mp hr').resolve_left (by norm_num)⟩

end Branch

namespace Contact

variable (w : Contact v k x p T j e)

include w

theorem branch : Branch v k x p T j :=
  ⟨w.pole,w.sign,w.large,w.small,w.polar,w.rotation.le⟩

theorem inverse : Near v.valuation p⁻¹ 0 := w.branch.inverse

theorem pn : p ≠ 0 := w.branch.pn

theorem radial (r : Forced k n x p T i b pp d f H) : i^2 = H ∧ b = 0 := w.branch.radial r

theorem residue (r : Forced k n x p T i b pp d f H) :
    Near v.valuation (Flow.z k n p x d) (j*(e+1/4-d)*k^2) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have h := w.pole
  obtain ⟨hi, hb⟩ := w.radial r
  have hm : C (k^2) (norm p T) d ∈ alg k :=
    add_mem (mul_mem (neg_mem (ofNat_mem _ 2)) r.hG)
      (mul_mem (sub_mem (div_mem (one_mem _) (ofNat_mem _ 4)) (r.rd.fixed.mem k))
        (pow_mem (self_mem k) 2))
  have hn := h.base (div_mem (mul_mem r.part (pow_mem (self_mem k) 2))
    (mul_mem (ofNat_mem _ 4) r.hm))
  have ha := (w.rotation.sub ((h.base hm).mul w.polar)).sub (hn.mul w.inverse)
  rw [forcedSpin r hi hb, mul_zero, sub_zero, add_mul, add_mul, mul_assoc
    (C _ _ _) T, add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right] at ha
  have h₁ : j*(2*norm p T+e*k^2) - C (k^2) (norm p T) d*(-j) =
      j*(e+1/4-d)*k^2 := by unfold C; ring
  rw [h₁] at ha
  simpa only [Flow.z, div_eq_mul_inv, mul_assoc] using ha

theorem unit (r : Forced k n x p T i b pp d f H) : v.valuation (A (k^2) d n) = 1 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hd : d ≠ 3 := by
    intro he
    have hz := w.residue r
    rw [Flow.z, A, he, sub_self, zero_mul, zero_div, zero_mul] at hz
    have hm := w.sign.fixed.mul ((w.fixed.add (fixed_div (show Fixed 1 from by simp [Fixed])
      (fixed_num 4))).sub (fixed_num 3))
    exact mul_ne_zero (mul_ne_zero w.sign.ne (sub_ne_zero.mpr w.slope)) (pow_ne_zero 2 r.hk.ne_zero)
      (w.pole.eq (mul_mem (hm.mem k) (pow_mem (self_mem k) 2)) (zero_mem _) hz.symm)
  exact w.pole.base_unit _ (div_mem (mul_mem (sub_mem (r.rd.fixed.mem k) (ofNat_mem _ 3))
    (pow_mem (pow_mem (self_mem k) 2) 2)) (mul_mem (ofNat_mem _ 4) r.hm))
    (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hd) (pow_ne_zero 2 (pow_ne_zero 2 r.hk.ne_zero)))
      (mul_ne_zero (by norm_num) r.hn))

theorem scale (r : Forced k n x p T i b pp d f H) :
    v.valuation (Flow.z k n p x d)*v.valuation p = v.valuation x^2 := by
  rw [Flow.z, map_mul, w.unit r, one_mul, map_div₀, map_pow,
    div_mul_cancel₀ _ ((v.valuation.ne_zero_iff).mpr w.pn)]

theorem size (r : Forced k n x p T i b pp d f H) : Size v.valuation p x := by
  refine ⟨w.pole.large, ?_⟩
  rw [← w.scale r]
  exact mul_le_of_le_one_left zero_le (w.residue r).le

theorem component (r : Forced k n x p T i b pp d f H) :
    Est v.valuation p x 1 T (-j) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hj := w.sign.fixed.mem k
  have hp := w.pn
  have hz := w.polar.sub (w.pole.base hj)
  have hu : 1 ≤ v.valuation (T*p⁻¹-j) := by
    by_contra! hl
    have ht := w.pole.eq (sub_mem (neg_mem hj) hj) (zero_mem _) (hz.symm.trans (Near.zero hl))
    exact (mul_ne_zero two_ne_zero w.sign.ne) (by linear_combination -ht)
  have h₁ : 1 ≤ v.valuation (T-j*p) := by
    rw [show T-j*p = (T*p⁻¹-j)*p by field_simp, map_mul]
    exact one_le_mul_of_one_le_of_one_le hu w.large.le
  have he : (T-(-j)*p)*(T-j*p) = norm p T := by
    unfold Tilt.norm
    linear_combination (-p^2)*w.sign.sq
  have hh := le_mul_of_one_le_right (show 0 ≤ v.valuation (T-(-j)*p) from zero_le) h₁
  rw [← map_mul, he] at hh
  have hv := hh.trans (w.pole.base r.hG).le
  refine ⟨w.size r, (w.pole.base (neg_mem hj)).le, ?_⟩
  rw [pow_one, pow_one]
  exact mul_le_mul_of_nonneg_right (hv.trans w.pole.large.le) zero_le

theorem contradiction (r : Forced k n x p T i b pp d f H) (hn : H ≠ 0)
    {c : ℕ → ℂ} (he : eval (initial c k n x p T) angularRow = 0) : False := by
  obtain ⟨hi, hb⟩ := w.radial r
  have hf := buildFlow r hi hb w.pole (w.component r)
  have hq := w.sign.fixed.mul ((w.fixed.add (fixed_div (show Fixed 1 from by simp [Fixed])
    (fixed_num 4))).sub r.rd.fixed)
  exact dominant r.hk r.rH.fixed hn w.sign r.rd.fixed hq r.hg r.G w.pole (w.size r)
    (w.residue r) (w.scale r) (hf.obstruction he)

end Contact

end

end QS.ParticularAlg.Joint
