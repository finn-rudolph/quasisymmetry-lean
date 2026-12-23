module

public import QS.Lib.MixedArcOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Eliminate the leading coefficients at a higher pole using the sign of a real polynomial.
With u = y/w and M = m x, the two necessary equations imply
(19 e² + 96 v) M = e² in residue. No extraction of complex roots is needed. -/

@[expose] public section

namespace QS.MixedArc.Place

variable {K : Type*} [Field K] [Algebra ℝ K] {v : Place K} {a b : K}

theorem Bound.times (h : v.Bound a 0) (h' : v.Bound b 0) : v.Bound (a*b) 0 :=
  (h.mul h').mono (by norm_num)

theorem Bound.square (h : v.Bound a 0) : v.Bound (a^2) 0 :=
  (h.pow 2).mono (by norm_num)

theorem Small.times (h : v.Small a 0) (h' : v.Bound b 0) : v.Small (a*b) 0 :=
  (h.mul h').mono (by norm_num)

theorem Small.scale (h : v.Small a 0) (h' : v.Bound b 0) : v.Small (b*a) 0 :=
  (h'.mulS h).mono (by norm_num)

theorem Small.cancel_unit (h : v.Small (a*b) 0) (h' : v.Exact a 0) : v.Small b 0 :=
  (h.cancel h').mono (by norm_num)

end QS.MixedArc.Place

namespace QS.RankMixed.MixedArc

open QS.MixedArc

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K] {v : Place K}

theorem balance_first {e V M u B F : K} (he : v.Bound e 0) (hM : v.Exact M 0)
    (hu : v.Bound u 0) (hB : v.Bound B 0)
    (hd : v.Small (M-1-2*u) 0) (ha : v.Small (8*B + e*M) 0)
    (hf : v.Small (8*B*u - 3*e*M^2/2 - 3*F) 0)
    (hr : v.Small (-6*e*F + 24*V*M^3 + 32*e*M*B + 288*B^2) 0) :
    v.Small (48*V*M^2 + 9*e^2*M - 2*e^2) 0 := by
  have h2 := (v.num 2).bound
  have h := (hr.sub (hf.scale (h2.times he))).sub (ha.times
    ((((v.num 36).bound.times hB).sub (((he.times hM.bound).div (v.num 2)).mono
      (by norm_num))).sub ((h2.times he).times hu)))
  apply Place.Small.cancel_unit _ hM
  convert (h.scale h2).add (hd.scale ((h2.times he.square).times hM.bound)) using 1
  ring

theorem balance_second {e V M u Y : K} (he : v.Bound e 0) (hV : v.Bound V 0)
    (hM : v.Exact M 0) (hu : v.Bound u 0)
    (hd : v.Small (M-1-2*u) 0) (ha : v.Small (8*(Y*u) + e*M) 0)
    (hp : v.Small (3*V*M^2 + e*(2*Y + Y*u)/4) 0) :
    v.Small (96*V*M*(M-1)-e^2*(3+M)) 0 := by
  have h2 := (v.num 2).bound
  have h : v.Small (96*V*M*u - e^2*(2+u)) 0 := by
    apply Place.Small.cancel_unit _ hM
    convert (hp.scale ((v.num 32).bound.times hu)).sub
      (ha.scale (he.times (h2.add hu))) using 1
    ring
  convert (h.scale h2).add (hd.scale
    ((((v.num 96).bound.times hV).times hM.bound).sub he.square)) using 1
  ring

private theorem balance_sign (e V : ℝ) (he : e ≠ 0) (hv : 0 < V) :
    e^2 * (48*V*e^2 + 9*e^2*(19*e^2+96*V) - 2*(19*e^2+96*V)^2) ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero 2 he)
  apply ne_of_lt
  have h := sq_pos_of_ne_zero he
  nlinarith [mul_pos h hv, sq_pos_of_ne_zero h.ne', sq_pos_of_ne_zero hv.ne']

theorem balance_false {e V M : K} {e₀ V₀ : ℝ}
    (he : e = algebraMap ℝ K e₀) (hv : V = algebraMap ℝ K V₀)
    (he₀ : e₀ ≠ 0) (hv₀ : 0 < V₀) (hM : v.Bound M 0)
    (hp : v.Small (48*V*M^2+9*e^2*M-2*e^2) 0)
    (hq : v.Small (96*V*M*(M-1)-e^2*(3+M)) 0) : False := by
  have he2 : v.Bound (e^2) 0 := by rw [he]; exact (v.real _).square
  have hV : v.Bound V 0 := by rw [hv]; exact v.real _
  let T := 19*e^2+96*V
  have hT : v.Bound T 0 := ((v.num 19).bound.times he2).add ((v.num 96).bound.times hV)
  have h : v.Small (T*M-e^2) 0 := by
    convert (hp.scale (v.num 2).bound).sub hq using 1
    unfold T
    ring
  have hc : v.Exact (e^2*(48*V*e^2+9*e^2*T-2*T^2)) 0 := by
    unfold T
    rw [he, hv]
    simpa only [map_add, map_mul, map_sub, map_pow, map_ofNat] using
      v.real_ne (balance_sign e₀ V₀ he₀ hv₀)
  apply hc.absurd
  convert (hp.scale hT.square).sub (h.scale
    ((((v.num 48).bound.times hV).times ((hT.times hM).add he2)).add
      (((v.num 9).bound.times he2).times hT))) using 1
  ring

end QS.RankMixed.MixedArc
