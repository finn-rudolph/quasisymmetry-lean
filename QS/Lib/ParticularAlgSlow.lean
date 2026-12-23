module

public import QS.Lib.ParticularAlgScale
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

include h r hr hs

theorem excludes {a : Germ} (ha : IsAlgebraic (extended k x) p)
    (hm : a ∈ alg k) (ht : Read (cone k x p T g) V (torque k n p T/y) a) : a = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  by_contra hn
  let s := 4*n*norm p T*k⁻¹^2
  let w := j*a/s
  have sn : s ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    r.hn) r.hg) (pow_ne_zero _ (inv_ne_zero r.hk.ne_zero))
  have sm : s ∈ alg k := mul_mem (mul_mem (mul_mem (ofNat_mem _ 4) r.hm)
    r.hG) (pow_mem (inv_mem (self_mem k)) 2)
  have wn : w ≠ 0 := div_ne_zero (mul_ne_zero h.sign.ne hn) sn
  have wm : w ∈ alg k := div_mem (mul_mem (h.sign.fixed.mem k) hm) sm
  have hw := h.base (inv_mem wm)
  apply h.impossible r (y := y*w) _ _ _ ha
  · rw [div_mul_eq_div_div,div_eq_mul_inv]
    simpa only [div_eq_mul_inv,zero_mul] using hr.mul hw
  · rw [div_mul_eq_div_div,div_eq_mul_inv]
    simpa only [div_eq_mul_inv,zero_mul] using hs.mul hw
  · have he := (ht.mul (h.base (inv_mem sm))).mul hw
    have hi : a*s⁻¹*w⁻¹ = -j := by
      rw [← div_eq_mul_inv,div_eq_iff wn]
      unfold w
      field_simp
      linear_combination h.sign.sq
    have hf : torque k n p T/y*s⁻¹*w⁻¹ = beta p T/(y*w) := by
      change s * beta p T/y*s⁻¹*w⁻¹ = _
      simp only [div_eq_mul_inv,mul_inv_rev]
      field_simp
    rwa [hi,hf] at he

end Cone

namespace Cone

variable (h : Cone V k x p T j g)
  (r : Forced k n x p T i b pp d f H)

include h r

theorem remainder :
    ∃ a, Read (cone k x p T g) V (Speed.offset k n p T i b pp d f*p⁻¹) a := by
  have hk := inv_mem (self_mem k)
  have hn := r.hm
  have hg := r.hG
  have a := h.base (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 12)) hn)
    (r.rb.fixed.mem _)) (pow_mem hk 2))
  have b' := h.base (mul_mem (mul_mem (ofNat_mem _ 4) hn)
    (sub_mem (mul_mem (sub_mem (pow_mem (r.ri.fixed.mem _) 2)
      (mul_mem (ofNat_mem _ 3) hg)) (pow_mem hk 2)) (r.rd.fixed.mem _)))
  have ht := (a.add (b'.mul h.t)).add ((h.base r.part).mul h.c)
  rw [Speed.offset,add_mul,add_mul,mul_assoc (4*n*_)]
  have hp := h.pn
  rw [show -12*n*b*p*k⁻¹^2*p⁻¹ = -12*n*b*k⁻¹^2 by field_simp]
  exact ⟨_,ht⟩

theorem first (ha : IsAlgebraic (extended k x) p) (he : g=x*p⁻¹ ∨ d=3) :
    i^2=H ∧ b=0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hp := h.pn
  have hx := h.pole.x_ne
  have hr : Read (cone k x p T g) V (p/(p*x)) 0 := by
    rw [show p/(p*x) = x⁻¹ by field_simp]
    exact h.l
  have hs : Read (cone k x p T g) V (x/(p*x)) 0 := by
    rw [show x/(p*x) = p⁻¹ by field_simp]
    exact h.c
  obtain ⟨u,hu⟩ := h.remainder r
  have hm := r.ri.fixed.sq.sub r.rH.fixed
  have hj : Fixed (-j) := by
    rw [Fixed,map_neg,show relative 1 j = 0 from h.sign.fixed,neg_zero]
  have hf := ((fixed_num 4).mul hm).add (((fixed_num 12).mul r.rb.fixed).mul hj)
  have hc : 4*(i^2-H)+12*b*(-j)=0 := by
    apply h.excludes r hr hs ha (hf.mem k)
    have hg := (h.base (mul_mem (sub_mem (r.rd.fixed.mem k) (ofNat_mem _ 3))
      (pow_mem (self_mem k) 2))).mul h.z
    have hd := (h.base (mul_mem (ofNat_mem _ 4) (hm.mem k))).add
      ((h.base (mul_mem (ofNat_mem _ 12) (r.rb.fixed.mem k))).mul h.t)
    have hz := (h.base (mul_mem (mul_mem (mul_mem (ofNat_mem _ 6) r.hm)
      (pow_mem (self_mem k) 2)) (r.rb.fixed.mem k))).mul h.c
    have hc := ((hg.add (hd.add hz)).add (hu.mul h.l))
    have he' : (d-3)*k^2*g = (d-3)*k^2*(x*p⁻¹) := by rcases he with he|he <;> simp [he]
    rw [show torque k n p T/(p*x) =
      (d-3)*k^2*g+(4*(i^2-H)+12*b*(T*p⁻¹)+6*n*k^2*b*p⁻¹)+
        Speed.offset k n p T i b pp d f*p⁻¹*x⁻¹ by
        rw [r.rot,he',slope]
        field_simp]
    simpa only [mul_zero,zero_add,add_zero] using hc
  have hh : i^2-H = j*(3*b) := by linear_combination hc/4
  obtain ⟨hl,hu'⟩ := h.sign.separate (by rw [map_sub,map_pow,r.ri.real,r.rH.real])
    (by rw [map_mul,map_ofNat,r.rb.real]) hh
  exact ⟨sub_eq_zero.mp hl, (mul_eq_zero.mp hu').resolve_left (by norm_num)⟩

theorem second (ha : IsAlgebraic (extended k x) p) (he : g=p*x⁻¹^2)
    (hi : i^2=H) (hb : b=0) : d=3 := by
  have hx := h.pole.x_ne
  have hp := h.pn
  have hr : Read (cone k x p T g) V (p/(x^2)) 0 := by
    rw [div_eq_mul_inv,← inv_pow,← he]
    exact h.z
  have hs : Read (cone k x p T g) V (x/(x^2)) 0 := by
    rw [show x/(x^2) = x⁻¹ by field_simp]
    exact h.l
  obtain ⟨u,hu⟩ := h.remainder r
  have hm := mul_mem (sub_mem (r.rd.fixed.mem k) (ofNat_mem _ 3)) (pow_mem (self_mem k) 2)
  have hz : (d-3)*k^2 = 0 := by
    apply h.excludes r hr hs ha hm
    rw [show torque k n p T/x^2 = (d-3)*k^2 + Speed.offset k n p T i b pp d f*p⁻¹*g by
      rw [r.rot,slope,hb,hi,he]
      field_simp
      ring]
    simpa only [mul_zero,add_zero] using (h.base hm).add (hu.mul h.z)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ r.hk.ne_zero))

theorem third (ha : IsAlgebraic (extended k x) p) (he : g=p*x⁻¹) :
    d=3 ∧ i^2=H ∧ b=0 := by
  have hx := h.pole.x_ne
  have hp := h.pn
  have hr : Read (cone k x p T g) V (p/(x^2)) 0 := by
    rw [show p/x^2=g*x⁻¹ by rw [he];field_simp]
    simpa only [zero_mul] using h.z.mul h.l
  have hs : Read (cone k x p T g) V (x/(x^2)) 0 := by
    rw [show x/(x^2) = x⁻¹ by field_simp]
    exact h.l
  obtain ⟨u,hu⟩ := h.remainder r
  have hm := mul_mem (sub_mem (r.rd.fixed.mem k) (ofNat_mem _ 3)) (pow_mem (self_mem k) 2)
  have hz : (d-3)*k^2 = 0 := by
    apply h.excludes r hr hs ha hm
    have hi := h.base (mul_mem (ofNat_mem _ 4)
      (sub_mem (pow_mem (r.ri.fixed.mem k) 2) (r.rH.fixed.mem k)))
    have hb := h.base (mul_mem (ofNat_mem _ 12) (r.rb.fixed.mem k))
    have hc := h.base (mul_mem (mul_mem (mul_mem (ofNat_mem _ 6) r.hm)
      (pow_mem (self_mem k) 2)) (r.rb.fixed.mem k))
    rw [show torque k n p T/x^2 = (d-3)*k^2 +
        (4*(i^2-H)*g+12*b*(T*p⁻¹)*g+6*n*k^2*b*x⁻¹)+Speed.offset k n p T i b pp d f*p⁻¹*(p/x^2) by
      rw [r.rot,he,slope]
      field_simp]
    simpa only [mul_zero,add_zero] using ((h.base hm).add (((hi.mul h.z).add
      ((hb.mul h.t).mul h.z)).add (hc.mul h.l))).add (hu.mul hr)
  have hd := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ r.hk.ne_zero))
  exact ⟨hd,h.first r ha (.inr hd)⟩

end Cone

end

end QS.ParticularAlg.Signed
