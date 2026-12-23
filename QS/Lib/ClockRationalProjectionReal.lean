module

public import QS.Lib.ClockRationalProjectionQuadModel
import QS.Data.ClockRationalProjectionRealCheck
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Quadratic orbit, including the exceptional locus of the linear solve. We never divide by 4vm+v−m. -/

public section

namespace QS.ClockCurve.Rational.Projection

private theorem orbit_fourth {n a g v m : ℂ} (hg : g ≠ 0)
    (hμ : a = n^2/(16*g)) (hq : a^2 = m^2*v*(v-1)) :
    n^4 = 4*((g*(1-2*v))^2-g*g)*((4*m+1)-1)^2 := by
  rw [hμ] at hq
  field_simp at hq
  linear_combination hq

theorem real (ok : LastChecks) (P : Parameters) (g L D a v m b d : ℂ)
    (hn : P.n ≠ 0) (hg : g ≠ 0) (_ha : a ≠ 0) (hm : m ≠ 0)
    (hv : v ≠ 0) (hv' : v-1 ≠ 0) (hv'' : 24*v-7 ≠ 0) (h₄ : 4*m+1 ≠ 0)
    (hL : v = 1-L/2) (hμ : a = P.n^2/(16*g)) (hq : a^2 = m^2*v*(v-1))
    (hB : P.b11 = 0) (hc : P.c21 = 0)
    (hΔ : P.b02-P.b20 = -1/2-3*g)
    (hC : 6*(P.c30-P.c12) = 58*g^2+8*g+1)
    (hD : D = 2*P.b02+P.pp)
    (hp : 6*(2*g-1)*(g+1)*L + (45*g+9)*D + 106*g^2 - 34*g + 4 -
      36*(g+1)*(P.n*P.I₂) + 18*P.pp = 0)
    (hb : b = -8*g*((2*g+1)*L-2*D-9*g-1)/P.n)
    (hd : d = 8*g*(-(2*g-1)*D-6*g^2+4*g)/P.n)
    (h : Equations P (-Complex.I*P.n*(-1))
      (jets P.n (-Complex.I*P.n*(-1)) (orbitData a v m b d))) : False := by
  let e : End := ⟨P,g,g,g*(1-2*v),4*m+1,D+3*g,fun _ => 0,Complex.I,X₀⁻¹,hn,hg,
    tr_top,eu_top,Complex.I_sq,orbit_fourth hg hμ hq⟩
  have he : Profiles e := by
    unfold e
    constructor <;> dsimp only
    · simp [hB]
    · rw [hB,mul_zero,sub_zero]; exact hΔ
    · rw [hc,mul_zero,sub_zero]; exact hC
    · rw [hc,mul_zero,add_zero]; exact hC
    · linear_combination -hD
  have eq : Equations e.P e.speed e.J := by
    rw [orbit_chart P g L D a v m b d hn hg hL hμ hb hd,
      show -Complex.I*P.n*(-1) = Complex.I*P.n by ring] at h
    rw [End.J,e.positive rfl rfl]
    exact h
  let w := (g⁻¹*(P.n*P.I₂)+4*v+8*v*m)/(4*m)
  have hw : 4*m*w + -4*v + -8*v*m = g⁻¹*(P.n*P.I₂) := by
    unfold w
    field_simp
    ring
  have model := Quad.chart_model e D v m w g⁻¹ rfl rfl rfl rfl (inv_mul_cancel₀ hg)
    hw (Quad.profile g D L v _ _ hg hL hp)
  exact Quad.excludes (Quad.guards hv hm hv' h₄ (inv_ne_zero hg) hv'')
    (Quad.cols model (he.last ok eq))

end QS.ClockCurve.Rational.Projection
