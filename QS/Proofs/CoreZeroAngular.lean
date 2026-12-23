module

public import QS.Proofs.CoreZeroResidual
import Mathlib.Tactic.Ring

/-! Two stationary estimates for a fixed transverse slot. -/

public section

namespace QS.CoreZero

open Filter Asymptotics Scale

variable {a s g z q y m T T' F F' H H' W W' U U' V V' J J' A : Scalar}

/-- With α the complex shear, here a = α, z = Lα, y = Dᵤα,
m = D²α(L,u), T = Kα, F = Ω(u), H = Ω(K), W = dΩ(u,K).
A prime denotes one L derivative with u held fixed. -/
theorem angular_main
    (ha : a =O[atTop] s) (hs : s =O[atTop] g)
    (hz : z =O[atTop] g) (hy : y =O[atTop] g)
    (ht : T =O[atTop] (a * a)) (ht' : T' =O[atTop] (a * a))
    (hf : F =O[atTop] (1 : Scalar)) (hf' : F' =O[atTop] (1 : Scalar))
    (hh' : (H' - A * z) =O[atTop] s)
    (hw : (W - A * y) =O[atTop] s) (hw' : (W' - A * m) =O[atTop] g)
    (hr : (a * W - 2 * y * H + 2 * T * F) =O[atTop] (a * s))
    (hr' : (z * W + a * W' - (2 * m * H + 2 * y * H') +
      (2 * T' * F + 2 * T * F')) =O[atTop] (a * s)) :
    ((2 * H - A * a) * y) =O[atTop] (a * s) ∧
      ((2 * H - A * a) * m + A * (z * y)) =O[atTop] (s * g) := by
  have hT := ht.trans (Scale.mul (Scale.refl a) ha)
  have hT' := ht'.trans (Scale.mul (Scale.refl a) ha)
  have has := Scale.mul ha hs
  constructor
  · have h := Scale.sub (Scale.add (Scale.mul (Scale.refl a) hw)
      (double (right hT hf))) hr
    convert h using 1
    ring
  · have hzw := Scale.mul hz hw
    have hyh := double (Scale.mul hy hh')
    rw [mul_comm g s] at hzw hyh
    have t := Scale.add (double (right hT' hf)) (double (right hT hf'))
    have h := Scale.sub (Scale.add
      (Scale.sub (Scale.add hzw (Scale.mul ha hw')) hyh) (t.trans has)) (hr'.trans has)
    convert h using 1
    ring

/-- The angular crossing estimates in cleared form. This only uses bounded shear
derivatives, plus the small quantities indicated in the hypotheses. -/
theorem angular_crossing
    (ha : a =O[atTop] s) (hne : ∀ᶠ n in atTop, a n ≠ 0)
    (hs : s =O[atTop] g) (hg : g =O[atTop] (1 : Scalar))
    (hz : z =O[atTop] g) (hy : y =O[atTop] g) (hm : m =O[atTop] (1 : Scalar))
    (hq : (a * a * q) =O[atTop] (1 : Scalar))
    (ht : T =O[atTop] (a * a)) (ht' : T' =O[atTop] (a * a))
    (hf : F =O[atTop] (1 : Scalar)) (hf' : F' =O[atTop] (1 : Scalar))
    (hh : H =O[atTop] s) (hd : H' =O[atTop] (1 : Scalar))
    (hh' : (H' - A * z) =O[atTop] s)
    (hw : (W - A * y) =O[atTop] s) (hw' : (W' - A * m) =O[atTop] g)
    (hu : U =O[atTop] (a * a * (a * a))) (hu' : U' =O[atTop] (a * a))
    (hv : V =O[atTop] (a * a * (a * a) * s)) (hv' : V' =O[atTop] (a * a * s))
    (hj : J =O[atTop] (a * a * s)) (hj' : J' =O[atTop] s)
    (eq : a * (a * W - 2 * y * H + 2 * T * F) =
      (F + 2 * a * y) * V - (H + 2 * a * T) * U - a * a * J)
    (eq' : (z + a * q) * (a * W - 2 * y * H + 2 * T * F) +
      a * (z * W + a * W' - (2 * m * H + 2 * y * H') + (2 * T' * F + 2 * T * F')) =
      (F' + (2 * z * y + 2 * a * m)) * V + (F + 2 * a * y) * V' -
      ((H' + (2 * z * T + 2 * a * T')) * U + (H + 2 * a * T) * U') -
      ((z * a + a * z) * J + a * a * J')) :
    ((2 * H - A * a) * y) =O[atTop] (a * s) ∧
      ((2 * H - A * a) * m + A * (z * y)) =O[atTop] (s * g) := by
  have ha0 := ha.trans (hs.trans hg)
  have hz0 := hz.trans hg
  have hy0 := hy.trans hg
  have ht0 := ht.trans (left ha0 ha0)
  have ht1 := ht'.trans (left ha0 ha0)
  have hc := Scale.add hf (left (double ha0) hy0)
  have hc' := Scale.add hf' (Scale.add (left (double hz0) hy0) (left (double ha0) hm))
  have hd0 := Scale.add hh (right (double ha) ht0)
  have hd' := Scale.add hd (Scale.add (left (double hz0) ht0) (left (double ha0) ht1))
  obtain ⟨hr, hr'⟩ := residual_bound ha0 hne hz0 hq hc hc' hd0 hd' ha hu hu' hv hv' hj hj' eq eq'
  exact angular_main ha hs hz hy ht ht' hf hf' hh' hw hw' hr hr'

end QS.CoreZero
