module

public import QS.Lib.ParticularAlgSeparable
public import QS.Lib.ParticularAlgStabilize
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.EndPoint

open Speed Tilt LaurentSeries

noncomputable section

variable {k n x p T i b pp d f H : Germ} {V : ValuationSubring Germ}

variable {R : Type} [CommRing R] [Algebra ℂ R] {j : Germ}
  (r : Forced k n x p T i b pp d f H)

open TaylorField

theorem signs : ∃ j : Germ, Sign j ∧ Sign (-j) := by
  let j := algebraMap ℂ Germ Complex.I
  have h : Sign j := by
    refine ⟨Fixed.scalar _, ?_, ?_⟩
    · unfold j
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    · unfold j
      rw [LaurentSeries.algebraMap_apply]
      ext m
      simp only [coeff_laurentMap, HahnSeries.C_apply, HahnSeries.coeff_single,
        HahnSeries.coeff_neg]
      split_ifs <;> simp
  exact ⟨j,h,⟨by rw [Fixed, map_neg, show relative 1 j = 0 from h.fixed, neg_zero],
    by linear_combination h.sq, by rw [map_neg, h.imag]⟩⟩

theorem Collapse.read {A : Subalgebra ℂ Germ} {D : Germ → Germ}
    (q : Collapse A V D R) {a : Germ} (ha : a ∈ A) :
    Image q a (q.proj ⟨a,ha⟩) := ⟨ha,rfl⟩

variable {q : Collapse (localRing k x p T) V (relative (x^2)) R}
  (hc : Image q x⁻¹ 0)

include hc in
theorem c_kills {u : Germ} (hu : u ∈ localRing k x p T) : Image q (u*x⁻¹) 0 := by
  simpa only [mul_zero] using (q.read hu).mul hc

include r hc in
theorem horizontal (hx : x ≠ 0) : Horizontal (alg k) q := by
  intro a
  obtain ⟨u,hu,he⟩ := base_rate r a.property
  have ha := q.read (baseIn a.property)
  refine ⟨_,ha,ha.diff.unique ?_⟩
  rw [relative_apply, he, div_eq_mul_inv, ← inv_pow,
    show (p-x)*u*x⁻¹^2 = (p*u*x⁻¹-u)*x⁻¹ by
      field_simp]
  exact c_kills hc (sub_mem (mul_mem (mul_mem pIn (baseIn hu)) cIn) (baseIn hu))

include r hc in
theorem beta_unit (hx : x ≠ 0) (hd : d ≠ 3) :
    ∃ a, Image q (beta p T*x⁻¹^2) a ∧ IsUnit a := by
  let B := 4*n*norm p T*k⁻¹^2
  have h₀ : (d-3)*k^2 ∈ alg k := mul_mem (sub_mem (r.rd.fixed.mem k)
    (ofNat_mem _ 3)) (pow_mem (self_mem k) 2)
  have hb : B⁻¹ ∈ alg k := inv_mem (denominator r).1
  have ha := q.read (baseIn h₀)
  have h₁ := q.read (baseIn hb)
  have h₂ := c_kills hc (line_mem r).1
  have h₃ := c_kills hc (mul_mem (line_mem r).2 cIn)
  have h := ((ha.add h₂).add h₃).mul h₁
  rw [add_zero, add_zero] at h
  refine ⟨_,?_, (ha.unit (mul_ne_zero (sub_ne_zero.mpr hd)
    (pow_ne_zero 2 r.hk.ne_zero)) (baseIn (inv_mem h₀))).mul
    (h₁.unit (inv_ne_zero (denominator r).2) (baseIn (inv_mem hb)))⟩
  have he : beta p T*x⁻¹^2 = ( (d-3)*k^2 + slope k n p T i b H*x⁻¹ +
      offset k n p T i b pp d f*x⁻¹*x⁻¹)*B⁻¹ := by
    calc
      _ = (torque k n p T*x⁻¹^2)*B⁻¹ := by
        change _ = (B*beta p T*x⁻¹^2)*_
        have hb₀ : B ≠ 0 := (denominator r).2
        field_simp
      _ = _ := by rw [r.rot]; field_simp
  rwa [he]

include r in
theorem polar_d (hj : Sign j) :
    relative (x^2) (p+j*T) =
      (alpha x p (norm p T) (-(k^2)/2)*x⁻¹*x⁻¹ + j*(beta p T*x⁻¹^2))*(p+j*T) := by
  rw [relative_apply, map_add, derivative_mul, hj.fixed.D, zero_mul, zero_add,
    (r.forced_rates r.rH.fixed.D r.G).components.1,
    (r.forced_rates r.rH.fixed.D r.G).components.2, div_eq_mul_inv, inv_pow]
  linear_combination -(beta p T*T*x⁻¹^2)*hj.sq

include r hc in
theorem vertical_unit (hx : x ≠ 0) (hd : d ≠ 3) (hj : Sign j)
    {z : R} (hz : Image q (p+j*T) z) : IsUnit (q.δ z) := by
  have hjm := hj.fixed.mem k
  have hj' := q.read (baseIn hjm)
  have hju := hj'.unit hj.ne (baseIn (inv_mem hjm))
  obtain ⟨a,ha,hu⟩ := beta_unit r hc hx hd
  have hα := c_kills hc (radial_rate (y := x) r cIn (by rw [mul_inv_cancel₀ hx]; exact one_mem _))
  have h := (hα.add (hj'.mul ha)).mul hz
  rw [zero_add, ← polar_d r hj] at h
  rw [hz.diff.unique h]
  apply (hju.mul hu).mul
  have hG := hz.mul ((q.read pIn).sub (hj'.mul (q.read tIn)))
  have he : (p+j*T)*(p-j*T) = norm p T := by
    unfold Tilt.norm
    linear_combination -T^2*hj.sq
  rw [he] at hG
  exact isUnit_of_mul_isUnit_left (hG.unit r.hg (baseIn (inv_mem r.hG)))

include r in
theorem profile_three (v : Pole k x V) (hb : V.valuation p ≤ 1)
    (ha : IsAlgebraic (fiberBase k x p) x) : d = 3 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  by_contra hd
  have hx := v.x_ne
  obtain ⟨R,_,_,q,hc⟩ := specialize_local (y := x^2) r
    (by rw [← inv_pow]; exact pow_mem cIn 2)
    (by rw [show x*(x^2)⁻¹ = x⁻¹ by field_simp]; exact cIn)
    (by rw [mul_inv_cancel_right₀ (pow_ne_zero 2 hx)]
        exact baseIn (sub_mem (r.rd.fixed.mem _) (ofNat_mem _ 3))) v hb
  obtain ⟨j,hj,_⟩ := signs
  have ht : Transcendental (alg k) x :=
    (Algebra.IsAlgebraic.transcendental_iff (base k) (alg k)).mp
      (fun hm => v.large.not_ge (v.base (mem_algebraicClosure_iff.mpr hm)).le)
  have hz := q.read (add_mem pIn (mul_mem (baseIn (hj.fixed.mem k)) tIn))
  exact (horizontal r hc hx).obstruction hz hc (inv_ne_zero hx)
    (polar_alg ht ha r.hG (hj.fixed.mem k)) (vertical_unit r hc hx hd hj hz)

end

end QS.ParticularAlg.EndPoint
