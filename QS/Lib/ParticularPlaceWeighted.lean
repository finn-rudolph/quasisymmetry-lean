module

public import QS.Lib.ParticularPlaceScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A single rescaling of the exact Q₂ equation. Multiply by t²w.
Here P = tp, X = tx, H = t/K, V = t²Y/K, A = twY, R = Kw,
P' = t²Dp, C = wG, C' = twDG, C'' = t²wD²G, U = tw(YDp-pDY).
In particular w need not be 1/G, which permits cancellation of the
two squares on the signed charts. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open scoped LaurentSeries WithZero

noncomputable section

def weighted {R : Type*} [CommRing R] (t w X P H V A K P' C C' C'' U n d f B I pp : R) :=
  4 * C'' - (8 * P + 2 * X) * C' - 4 * X * P * (C - I ^ 2 * w) + 8 * n ^ 2 * H ^ 2 * C +
    H * (t * n ^ 2 * d * w - 8 * n * I * t * C + 4 * n * (A * I ^ 2 + U) - 12 * n * B * P * w)
    - 12 * n * V * C + 2 * n ^ 2 * t ^ 2 * (C - I ^ 2 * w) -
    4 * n * t * A * (1 + d) + 4 * n * t ^ 2 * I * w + 12 * X * A * B - 2 * t ^ 2 * pp * w +
    K * (t ^ 2 * n ^ 2 * f + 6 * n * t * X * B + d * X ^ 2 - 6 * X * P + 2 * P')

theorem weighted_eq {R : Type*} [CommRing R] (t w x p H Y K p' Y' G G' G'' n d f B I pp : R) :
    weighted t w (t * x) (t * p) (t * H) (t ^ 2 * H * Y) (t * w * Y)
      (K * w) (t * t * p') (w * G) (t * w * G') (t * (t * w) * G'')
      (t * w * (Y * p' - p * Y')) n d f B I pp =
    t ^ 2 * w * (qRest H x p Y p' Y' G G' G'' n d B I pp + K * qHead x p p' n d f B) := by
  unfold weighted qHead qRest
  ring

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {r : PressureProfiles}

theorem weighted_limit (hv : IsPlace v)
    {t w X P H V A K P' C C' C'' U : F} {a b c d e f g i j l m o : ℂ}
    (ht : HasLimit v t 0) (hw : HasLimit v w a) (hx : HasLimit v X b)
    (hp : HasLimit v P c) (hh : HasLimit v H d) (hy : HasLimit v V e)
    (ha : HasLimit v A f) (hk : HasLimit v K g) (hp' : HasLimit v P' i)
    (hc : HasLimit v C j) (hc' : HasLimit v C' l) (hc'' : HasLimit v C'' m)
    (hu : HasLimit v U o) (N D L B I pp : ℂ) :
    HasLimit v (weighted t w X P H V A K P' C C' C'' U (algebraMap ℂ F N) (algebraMap ℂ F D)
      (algebraMap ℂ F L) (algebraMap ℂ F B) (algebraMap ℂ F I) (algebraMap ℂ F pp))
      (weighted 0 a b c d e f g i j l m o N D L B I pp) := by
  have n := limit_const v N
  have p := limit_const v pp
  have b' := limit_const v B
  have i' := limit_const v I
  have d' := limit_const v D
  have f' := limit_const v L
  have two := limit_two v
  have four := limit_num v 4
  have six := limit_num v 6
  have eight := limit_num v 8
  have twelve := limit_num v 12
  have n2 := n.pow hv 2
  have i2 := i'.pow hv 2
  have t2 := ht.pow hv 2
  have c0 := hc.sub (i2.mul hw hv)
  have a1 := (four.mul hc'' hv).sub (((eight.mul hp hv).add (two.mul hx hv)).mul hc' hv)
  have a2 := (a1.sub (((four.mul hx hv).mul hp hv).mul c0 hv)).add
    (((eight.mul n2 hv).mul (hh.pow hv 2) hv).mul hc hv)
  have d1 := (((ht.mul n2 hv).mul d' hv).mul hw hv).sub
    ((((eight.mul n hv).mul i' hv).mul ht hv).mul hc hv)
  have d2 := (d1.add ((four.mul n hv).mul ((ha.mul i2 hv).add hu) hv)).sub
    ((((twelve.mul n hv).mul b' hv).mul hp hv).mul hw hv)
  have a3 := (a2.add (hh.mul d2 hv)).sub (((twelve.mul n hv).mul hy hv).mul hc hv)
  have a4 := (a3.add (((two.mul n2 hv).mul t2 hv).mul c0 hv)).sub
    ((((four.mul n hv).mul ht hv).mul ha hv).mul ((limit_one v).add d') hv)
  have a5 := ((a4.add ((((four.mul n hv).mul t2 hv).mul i' hv).mul hw hv)).add
    (((twelve.mul hx hv).mul ha hv).mul b' hv)).sub (((two.mul t2 hv).mul p hv).mul hw hv)
  have k1 := ((t2.mul n2 hv).mul f' hv).add ((((six.mul n hv).mul ht hv).mul hx hv).mul b' hv)
  have k2 := ((k1.add (d'.mul (hx.pow hv 2) hv)).sub ((six.mul hx hv).mul hp hv)).add
    (two.mul hp' hv)
  exact a5.add (hk.mul k2 hv)

theorem CurveD2 (h : Curve F k) (f : F) :
    h.diff (h.diff (f ^ 2)) = 2 * (h.diff f ^ 2 + f * h.diff (h.diff f)) := by
  have e : h.diff 2 = 0 := by simpa only [map_ofNat] using h.diff_const 2
  rw [h.diff_sq, h.diff_mul, h.diff_mul, e]
  ring

theorem QIdentity.weighted_zero (hq : QIdentity h r x p Y) (t w : F) :
    let G := p ^ 2 + Y ^ 2
    weighted t w (t * x) (t * p) (t * k⁻¹ ^ 2) (t ^ 2 * k⁻¹ ^ 2 * Y) (t * w * Y)
      (k ^ 2 * w) (t * t * h.diff p) (w * G) (t * w * h.diff G)
      (t * (t * w) * h.diff (h.diff G)) (t * w * (Y * h.diff p - p * h.diff Y))
      (algebraMap ℂ F (r.n : ℂ)) (algebraMap ℂ F (dCoef r)) (algebraMap ℂ F (fCoef r))
      (algebraMap ℂ F (r.b 1 1 : ℂ)) (algebraMap ℂ F (r.I₂ : ℂ))
      (algebraMap ℂ F (r.pp : ℂ)) = 0 := by
  dsimp only
  rw [weighted_eq, h.diff_add, h.diff_add, CurveD2, CurveD2, h.diff_sq, h.diff_sq,
    mul_assoc 2 p, mul_assoc 2 Y, ← mul_add, ← mul_add, ← add_assoc (h.diff p ^ 2 + _)]
  simp only [dCoef, fCoef, map_add, map_mul, map_sub, map_neg, map_one, map_ofNat]
  unfold QIdentity qJet at hq
  dsimp only at hq
  rw [hq, mul_zero]

end

end QS.PressurePlace.Rows
