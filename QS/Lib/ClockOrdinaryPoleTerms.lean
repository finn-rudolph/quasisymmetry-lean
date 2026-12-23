module

public import QS.Lib.ClockOrdinaryPoleArithmetic
public import QS.Lib.ClockOrdinaryPoleVariation
public import QS.Lib.ClockOrdinaryPoleCancel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recover the actual regular remainders from the first two
coefficients of the lifted polynomials. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series

variable {u : Curve} {v : Place} {h : OrdinaryPole u v} {m : ℕ} {a r X : ℂ}
  {f : Ser} {p : Polynomial ℂ}

theorem Fits.first (hp : Fits h (m+1) (f/u.k) p) (ha : p.coeff 0 = a) :
    Fits h m (f-c a*u.k) p.divX := by
  convert hp.remainder ha using 1
  rw [q,div_inv_eq_mul,sub_mul,div_mul_cancel₀ _ u.nk]

theorem Fits.second (hp : Fits h (m+1+1) (f/u.k) p) (ha : p.coeff 0 = a)
    (hb : p.coeff 1 = 0) : (f-c a*u.k)*u.k ∈ v.reg := by
  have ht := ((hp.first ha).remainder (a := 0) (by rw [Polynomial.coeff_divX]; exact hb)).regular
  rw [map_zero,sub_zero,q,div_inv_eq_mul] at ht
  exact ht

theorem Approx.spin (w : Approx h X r 0 3) : u.Y ∈ v.reg := by
  simpa only [map_zero,zero_mul,sub_zero] using (w.hy.first w.y₀).regular

theorem Approx.linear (w : Approx h r r 0 3) (hp : w.p.coeff 1 = 0) (hx : w.x.coeff 1 = 0) :
    LinearTerms u v r :=
  ⟨w.hp.second w.p₀ hp,w.hx.second w.x₀ hx,w.spin⟩

theorem Approx.fast (w : Approx h 0 r 0 3) (hp : w.p.coeff 1 = 0) (ha : w.x.coeff 1 = a)
    (hs : a^2 = -u.n^2/2) (hx : w.x.coeff 2 = 2*r*u.n^2) :
    FastTerms u v r a := by
  refine ⟨hs,w.hp.second w.p₀ hp,?_,w.spin⟩
  have hz := w.hx.first w.x₀
  rw [map_zero,zero_mul,sub_zero] at hz
  have h₁ := hz.remainder (a := a) (by rw [Polynomial.coeff_divX]; exact ha)
  have h₂ := (h₁.remainder (a := 2*r*u.n^2) (by
    rw [Polynomial.coeff_divX,Polynomial.coeff_divX]; exact hx)).regular
  rw [q,div_inv_eq_mul,div_inv_eq_mul,sub_mul u.x,mul_comm u.x] at h₂
  exact h₂

end Series

end

end QS.ClockCurve.Curve.OrdinaryPole
