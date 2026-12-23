module

public import QS.Proofs.CoreZeroScale
import Mathlib.Tactic.Ring

/-! Stationary obstruction. Write a for the complex shear, y = (N − iL)a, z = La, m = D²a(L,N −
iL). The factor c = 2Ω(K) − Aa has not been divided by a. Here A = β(K). The affine current
gives d m = O(s y), with d = DΨ(N), directly from the NL and LL entries. We never divide by
the shear, the trace of the Hessian, or the size of the departure. -/

public section

namespace QS.CoreZero

open Asymptotics Filter

variable {a y z m d s A c : Scalar}

theorem transverse_lower (hs : s =o[atTop] y)
    (he : (y + 2 * ((fun _ : ℕ => Complex.I) * z)) =O[atTop] s) :
    y =O[atTop] z := by
  have h : (y - (y + 2 * ((fun _ : ℕ => Complex.I) * z))) =O[atTop] z := by
    rw [sub_add_cancel_left]
    exact (Scale.double (Scale.imag (Scale.refl z))).neg_left
  exact (he.trans_isLittleO hs).right_isBigO_sub.trans h

/-- First differentiated angular equation: c is negligible relative to
a, so the transverse component of K controls a. Only its upper bound
in terms of the primitive gradient is needed. -/
theorem stationary_size (hy : ∀ᶠ n in atTop, y n ≠ 0) (hs : s =o[atTop] y)
    (hA : (1 : Scalar) =O[atTop] A)
    (h0 : (c - A * a) =O[atTop] d)
    (h1 : (c * y) =O[atTop] (a * s)) : c =O[atTop] d := by
  have small : c =o[atTop] a :=
    Scale.small_cancel hy (h1.trans_isLittleO ((Scale.refl a).mul_isLittleO hs))
  have unit : a =O[atTop] (A * a) := Scale.unscale hA
  have absorb : (A * a) =O[atTop] (A * a - c) :=
    (small.trans_isBigO unit).right_isBigO_sub
  have rest : (A * a - c) =O[atTop] d := by
    rw [show A * a - c = -(c - A * a) by ring]
    exact h0.neg_left
  exact small.isBigO.trans (unit.trans (absorb.trans rest))

/-- Two differentiated pressure rows against a mixed current bound are
inconsistent on any sequence with s = o(y). -/
theorem stationary_false (hy : ∀ᶠ n in atTop, y n ≠ 0) (hs : s =o[atTop] y)
    (he : (y + 2 * ((fun _ : ℕ => Complex.I) * z)) =O[atTop] s)
    (hA : (1 : Scalar) =O[atTop] A)
    (h0 : (c - A * a) =O[atTop] d)
    (h1 : (c * y) =O[atTop] (a * s))
    (h2 : (c * m + A * (z * y)) =O[atTop] (s * y))
    (hm : (d * m) =O[atTop] (s * y)) : False := by
  have hc := stationary_size hy hs hA h0 h1
  have cm := (Scale.mul hc (Scale.refl m)).trans hm
  have h := Scale.sub h2 cm
  rw [add_sub_cancel_left] at h
  have hz : z =O[atTop] s := Scale.cancel hy ((Scale.unscale hA).trans h)
  exact Scale.impossible hy (((transverse_lower hs he).trans hz).trans_isLittleO hs)

/-- Mixed component of the differentiated current identity. All entries
refer to fixed ambient directions at each point. The slope can be zero. -/
theorem mixed_bound {j b x j₂ x₂ p₂ : Scalar}
    (h : (j₂ - b * x₂) * d = (j - b * x) * p₂)
    (hd : d =O[atTop] s) (hj : j =O[atTop] y) (hb : b =O[atTop] y)
    (hx : x =O[atTop] (1 : Scalar)) (hx₂ : x₂ =O[atTop] (1 : Scalar))
    (hp₂ : p₂ =O[atTop] s) : (d * j₂) =O[atTop] (s * y) := by
  have h' : d * j₂ = d * (b * x₂) + p₂ * (j - b * x) := by
    rw [mul_comm p₂, ← h]
    ring
  rw [h']
  exact Scale.add (Scale.mul hd (Scale.right hb hx₂))
    (Scale.mul hp₂ (Scale.sub hj (Scale.right hb hx)))

end QS.CoreZero
