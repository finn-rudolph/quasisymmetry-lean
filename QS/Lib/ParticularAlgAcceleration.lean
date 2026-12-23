module

public import QS.Lib.ParticularAlgKinematics
public import QS.Lib.ParticularAlgDominant
import Mathlib.Tactic.Ring

/-! Differentiate the prescribed angular momentum twice before
estimating. Only the constant term needs algebraicity in k. -/

@[expose] public section

namespace QS.ParticularAlg.Joint

open Cert Symbols Tilt TaylorField LaurentSeries

noncomputable section

theorem dmul (a b : Germ) : D (a*b) = D a * b + a * D b := derivative_mul _ _

theorem dsq (a : Germ) : D (a^2) = 2*a*D a := by
  rw [pow_two, dmul]
  ring

theorem dnum (m : ℕ) [m.AtLeastTwo] : D (OfNat.ofNat m) = 0 :=
  (Speed.fixed_num m).D

namespace Flow

variable {v : ValuationSubring Germ} {k n p T x j G d F : Germ}
  (h : Flow v k n p T x j G d F)
include h

theorem drad : Est v.valuation p x 2 (D (radial p T)) (S (k^2) G d j (z k n p x d)) := by
  have hr := h.base (show R (k^2) ∈ alg k from
    div_mem (neg_mem (pow_mem (self_mem k) 2)) (ofNat_mem _ 4))
  have he : D (radial p T) = R (k^2) * (2*(p-x)^2+D (p-x)) := by
    rw [h.r, dmul, h.dr]
    ring
  rw [he]
  simpa only [one_pow, mul_one, S] using
    hr.mul (((Est.num h.comp.size 2).mul h.delta.sq).add h.dl)

theorem dspin : D (spin p T) =
    4*(A (k^2) d n*x^2)*(p-x) + 2*A (k^2) d n*(x*D x) +
    2*M (k^2) d*(p-x)*T + C (k^2) G d*D T + D F := by
  rw [h.jrow]
  simp only [map_add, dmul, dsq, h.da, h.dc]
  ring

theorem xd : Est v.valuation p x 2 (x*D x) 0 := by
  apply Est.drop h.comp.size (m := 1)
  rw [map_mul, pow_one]
  exact mul_le_mul_of_nonneg_left h.dx zero_le

theorem dang : Est v.valuation p x 2 (D (spin p T)) (B (k^2) G d j (z k n p x d)) := by
  have h₀ := h.comp.size
  have hr := (h.base h.a).mul (Est.ratio h₀)
  have he := (((((Est.num h₀ 4).mul hr).mul h.delta).add
    (((Est.num h₀ 2).mul (h.base h.a)).mul h.xd)).add
    ((((Est.num h₀ 2).mul (h.base h.m)).mul h.delta).mul h.comp)).add
    ((h.base h.c).mul h.dt)
  have hf := Est.lower (m := 1) h₀ (a := D F) (by simpa using h.first h.aux)
  rw [h.dspin]
  simpa only [mul_one, mul_zero, add_zero, B, z] using he.add hf

theorem ddt : Est v.valuation p x 3 (D (D T)) (U (k^2) G d j (z k n p x d)) := by
  have he : D (D T) = (D (radial p T)*T - radial p T * D T +
      D (spin p T)*p + spin p T*D p)/G := by
    apply (eq_div_iff h.nz).mpr
    rw [← h.ge, Tilt.norm]
    simp only [radial, spin, map_add, map_sub, dmul]
    ring
  rw [he]
  simpa only [mul_one, U] using ((((h.drad.mul h.comp).sub (h.rad.mul h.dt)).add
    (h.dang.mul (Est.pole h.comp.size))).add (h.ang.mul h.dp)).div_const
    (h.pole.base (inv_mem h.g)).le

theorem ddspin : D (D (spin p T)) =
    (16*(p-x)^2+4*D (p-x))*(A (k^2) d n*x^2) + 16*A (k^2) d n*(p-x)*(x*D x) +
    2*A (k^2) d n*((D x)^2+x*D (D x)) +
    M (k^2) d*((4*(p-x)^2+2*D (p-x))*T + 4*(p-x)*D T) +
    C (k^2) G d*D (D T) + D (D F) := by
  rw [h.dspin]
  simp only [map_add, dmul, dsq, dnum 2, dnum 4, h.da, h.dc, h.dm]
  ring

theorem ddang : Est v.valuation p x 3 (D (D (spin p T))) (N (k^2) G d j (z k n p x d)) := by
  have h₀ := h.comp.size
  have h₁ := (((Est.num h₀ 16).mul h.delta.sq).add ((Est.num h₀ 4).mul h.dl)).mul
    ((h.base h.a).mul (Est.ratio h₀))
  have h₂ := (((Est.num h₀ 16).mul (h.base h.a)).mul h.delta).mul h.xd
  have h₃ : Est v.valuation p x 3 ((D x)^2) 0 := by
    apply Est.lower (m := 2) h₀
    rw [map_pow]
    exact pow_le_pow_left₀ zero_le h.dx _
  have h₄ : Est v.valuation p x 3 (x*D (D x)) 0 := by
    apply Est.drop (m := 2) h₀
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left h.ddx zero_le
  have h₅ := ((Est.num h₀ 2).mul (h.base h.a)).mul (h₃.add h₄)
  have h₆ := (((Est.num h₀ 4).mul h.delta.sq).add ((Est.num h₀ 2).mul h.dl)).mul h.comp
  have h₇ := ((Est.num h₀ 4).mul h.delta).mul h.dt
  have h₈ := (h.base h.m).mul (h₆.add h₇)
  have h₉ := (h.base h.c).mul h.ddt
  have hh := Est.lower (m := 2) h₀ (h.second h.aux)
  rw [h.ddspin]
  simpa only [mul_one, one_pow, add_zero, mul_zero, N, z] using
    ((((h₁.add h₂).add h₅).add h₈).add h₉).add hh

theorem obstruction {c : ℕ → ℂ} (he : eval (initial c k n x p T) angularRow = 0) :
    v.valuation (main k G d j (z k n p x d)) * v.valuation p ≤ v.valuation x := by
  have ht := Data.test ⟨h.pole, h.freq, h.ge.symm ▸ h.g, h.ge.symm ▸ h.nz, h.comp,
    h.dp, h.dt, h.ddt, h.rad, h.drad, h.ang, h.dang, h.ddang⟩ c he
  rw [h.ge] at ht
  exact ht

end Flow

end

end QS.ParticularAlg.Joint
