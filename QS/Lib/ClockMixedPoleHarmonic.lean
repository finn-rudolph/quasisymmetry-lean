module

public import QS.Lib.ClockMixedPoleParameters
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transform the global Laurent identity to one polynomial relation
modulo the requested power of X. The free real constant and both tails
are retained. -/

public section

namespace QS.ClockCurve.Curve.Mixed

open ActiveClock TaylorField
open scoped ComplexConjugate

variable {u : Curve} {w : EndPlace u} {r L t h : ℂ} {a b : ℝ}

theorem laurent (he : u.H a b = c h + u.Principal a b r L +
    laurentConj (u.Principal a b r L)) (t : ℂ) :
    ev u (JetData.laurent (params u r L t h) a b) = q u^2 * u.H a b := by
  rw [he,Principal,map_add laurentConj,map_mul laurentConj,map_pow laurentConj,
    map_mul laurentConj,u.phase.star,conj_c,conj_c]
  simp only [JetData.laurent,map_add (ev u),map_mul (ev u),map_pow (ev u),ev_X,ev_C]
  change c (u.leadingH a r)+c (u.nextH a b r L)*q u+c h*q u^2+
    c (conj (u.nextH a b r L))*q u^3+c (conj (u.leadingH a r))*q u^4 = _
  rw [q]
  have hn := u.nz
  field_simp
  ring

theorem H_scale (u : Curve) (a b : ℝ) :
    c u.n^2 * ((u.p*u.k⁻¹)^2 + (u.Y/u.k)^2 - c a -
      c ((b:ℂ)/2) * (1 + u.x^2 * c u.n⁻¹^2 + u.k⁻¹^4)) =
    (u.z/u.k)^2 * (q u^2 * u.H a b) := by
  rw [H,G,F,K,q,map_div₀,map_ofNat,map_inv₀]
  have hn := u.cn
  have hk := u.nk
  have hz := u.nz
  have h₂ := two_ne
  field_simp

theorem Approx.harmonic {m : ℕ} {j : JetData} (v : Approx w m j)
    (he : u.H a b = c h + u.Principal a b r L + laurentConj (u.Principal a b r L)) (t : ℂ) :
    Polynomial.X^(m+1) ∣ j.relation (params u r L t h) a b := by
  have hf := ((Fits.one w m).add ((v.x.pow 2).mul ((Fits.num w m u.n⁻¹).pow 2))).add
    (v.inv.pow 4)
  have hg := ((((v.p.mul v.inv).pow 2).add (v.y.pow 2)).sub (Fits.num w m a)).sub
    ((Fits.num w m ((b:ℂ)/2)).mul hf)
  have hl := Fits.exact_ev w m (JetData.laurent (params u r L t h) a b)
  rw [laurent he] at hl
  have hh := ((Fits.num w m u.n).pow 2).mul hg
  rw [H_scale] at hh
  exact hh.same ((v.Z.pow 2).mul hl)

end QS.ClockCurve.Curve.Mixed

end
