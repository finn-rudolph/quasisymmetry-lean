module

public import QS.Proofs.CoreZeroScale
import Mathlib.Tactic.Ring

/-! Error bounds in the angular crossing. Work directly with the polynomial identity, using the
normalization χ = 1 at the selected point. Contract the remainder before estimating it. For
the amplitude derivative only the bound a² Lχ = O(1) is needed. -/

public section

namespace QS.CoreZero

open Filter Asymptotics
open Scale

variable {a s z q C C' D D' U U' V V' J J' R R' : Scalar}

/-- Control the angular residual and its derivative. In this lemma
C and D are the two coefficients of the remainders V and U. -/
theorem residual_bound
    (ha : a =O[atTop] (1 : Scalar)) (hne : ∀ᶠ n in atTop, a n ≠ 0)
    (hz : z =O[atTop] (1 : Scalar)) (hq : (a * a * q) =O[atTop] (1 : Scalar))
    (hc : C =O[atTop] (1 : Scalar)) (hc' : C' =O[atTop] (1 : Scalar))
    (hd : D =O[atTop] s) (hd' : D' =O[atTop] (1 : Scalar))
    (has : a =O[atTop] s)
    (hu : U =O[atTop] (a * a * (a * a))) (hu' : U' =O[atTop] (a * a))
    (hv : V =O[atTop] (a * a * (a * a) * s)) (hv' : V' =O[atTop] (a * a * s))
    (hj : J =O[atTop] (a * a * s)) (hj' : J' =O[atTop] s)
    (eq : a * R = C * V - D * U - a * a * J)
    (eq' : (z + a * q) * R + a * R' =
      C' * V + C * V' - (D' * U + D * U') - ((z * a + a * z) * J + a * a * J')) :
    R =O[atTop] (a * s) ∧ R' =O[atTop] (a * s) := by
  have haa := left ha ha
  have hsmall : (a * a) =O[atTop] s := left ha has
  have hr : R =O[atTop] (a * a * s * a) := by
    apply Scale.cancel hne
    rw [mul_comm R, eq, show a * a * s * a * a = a * a * (a * a) * s by ring]
    have hdu := Scale.mul hd hu
    rw [mul_comm s] at hdu
    have hjj := Scale.mul (Scale.refl (a * a)) hj
    rw [← mul_assoc (a * a) (a * a) s] at hjj
    exact Scale.sub (Scale.sub (left hc hv) hdu) hjj
  have hr0 : R =O[atTop] (a * a * s) := hr.trans (right (Scale.refl _) ha)
  have hrq : (a * q * R) =O[atTop] (a * a * s) := by
    refine (Scale.mul (Scale.refl (a * q)) hr).trans ?_
    rw [show a * q * (a * a * s * a) = (a * a * q) * (a * a * s) by ring]
    exact left hq (Scale.refl _)
  have hv0 : V =O[atTop] (a * a * s) := by
    rw [mul_assoc (a * a) (a * a) s] at hv
    exact hv.trans (left haa (Scale.refl _))
  have hu0 : U =O[atTop] (a * a * s) := hu.trans (Scale.mul (Scale.refl _) hsmall)
  have hdu' := Scale.mul hd hu'
  rw [mul_comm s] at hdu'
  have hzj := left (Scale.add (left hz ha) (left ha hz)) hj
  have he := Scale.sub (Scale.sub (Scale.add (left hc' hv0) (left hc hv'))
    (Scale.add (left hd' hu0) hdu')) (Scale.add hzj (Scale.mul (Scale.refl (a * a)) hj'))
  rw [← eq'] at he
  have hrz := Scale.add (left hz hr0) hrq
  rw [← add_mul] at hrz
  have he' := Scale.sub he hrz
  rw [add_sub_cancel_left, mul_comm a R', show a * a * s = a * s * a by ring] at he'
  refine ⟨hr0.trans ?_, Scale.cancel hne he'⟩
  rw [mul_assoc]
  exact left ha (Scale.refl _)

end QS.CoreZero
