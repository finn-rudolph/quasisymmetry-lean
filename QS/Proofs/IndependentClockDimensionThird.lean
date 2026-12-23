module

public import QS.Proofs.IndependentClockDimensionData
public import QS.Lib.IndependentClockDimensionLine
import QS.Lib.MomentFieldValuationPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Construct the pole of p over the ordinary tilt field, check non-isotropy at the residue, and
bound all three rates. -/

public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock ActiveClock.Polar IntermediateField LaurentSeries MomentField

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

private theorem affine_orders {K : Type*} [Field K] {o : K → ℚ}
    {p y a b : K} (ho : IsOrder o)
    (hp : p ≠ 0) (hord : o p = -1) (he : y = a*p+b)
    (ha : OrdGe o a 0) (hb : OrdGe o b 0)
    (hq : 1+a^2 ≠ 0) (hu : o (1+a^2) = 0) :
    OrdGe o y (-1) ∧ o (p^2 + y^2) = -2 := by
  have hy : OrdGe o y (-1) := by
    rw [he]
    exact ho.ge_add ((ho.ge_mul ha (.of_eq hord)).mono (by norm_num)) (hb.mono (by norm_num))
  have hl := ho.mul _ _ hq (pow_ne_zero 2 hp)
  rw [hu, ho.pow hp, hord] at hl
  norm_num at hl
  have hn := mul_ne_zero hq (pow_ne_zero 2 hp)
  have htail : OrdGe o (a*p*b + y*b) (-1) := ho.ge_add
    ((ho.ge_mul (ho.ge_mul ha (.of_eq hord)) hb).mono (by norm_num))
    ((ho.ge_mul hy hb).mono (by norm_num))
  refine ⟨hy, ?_⟩
  rw [show p^2 + y^2 = (1+a^2)*p^2 + (a*p*b + y*b) by rw [he]; ring]
  exact (ho.add_exact hn hl htail (by norm_num)).2

theorem line_at_pole (h : Chart d J s)
    (hx : IsAlgebraic (base d s) (taylorAt d.x s))
    (hp : Transcendental (tilt d s) (taylorAt d.pD s)) :
    ∃ (o : ℂ⸨X⸩ → ℚ) (a b : ℂ⸨X⸩), laurentConj a = a ∧ laurentConj b = b ∧
      Pole.Line (polarPoint d s) laurentD.intDeriv o (tilt d s) a b := by
  obtain ⟨a, ha, b, hb, hra, hrb, he⟩ := real_affine h.regular h.center h.rows hx
  obtain ⟨o, ho, hc, hpo⟩ := exists_isOrder_pole hp
  have hf : ∀ z ∈ tilt d s, z ≠ 0 → o z = 0 :=
    fun z hz hn => hc ⟨z, hz⟩ (fun h => hn (congrArg Subtype.val h))
  have hge : ∀ z ∈ tilt d s, OrdGe o z 0 :=
    fun z hz => or_iff_not_imp_left.mpr (fun hn => (hf z hz hn).ge)
  have hpn : taylorAt d.pD s ≠ 0 := by
    intro hz
    apply hp
    rw [hz]
    exact algebraic_of_mem (zero_mem _)
  have hq := no_real_isotropic hra
  obtain ⟨hy, hg⟩ := affine_orders ho hpn hpo he (hge a ha) (hge b hb) hq
    (hf _ (add_mem (one_mem _) (pow_mem ha 2)) hq)
  refine ⟨o, a, b, hra, hrb, ⟨⟨h.orbit, ho, ?_, ?_, hy, hpn, hpo, hg⟩,
    hf, h.tilt_deriv hx, ha, hb, he, hq⟩⟩
  · exact fun n => hf _ (intCast_mem _ n)
  · exact fun i hi h₁ h₂ h₃ => hf _ (h.fixed i hi h₁ h₂ h₃)

/-- The bounded rate input to the correction on the angular conic.
The full residue comparison is separate from finding and bounding the pole. -/
structure BoundedLine (d : PressureData) (s : ℝ) (o : ℂ⸨X⸩ → ℚ) (a b : ℂ⸨X⸩) : Prop where
  line : Pole.Line (polarPoint d s) laurentD.intDeriv o (tilt d s) a b
  realSlope : TaylorField.laurentConj a = a
  realIntercept : TaylorField.laurentConj b = b
  A : OrdGe o (polarPoint d s 40) (-1)
  W : OrdGe o (polarPoint d s 41) (-1)
  H : OrdGe o (polarPoint d s 42) (-2)

theorem bounded_line (h : Chart d J s)
    (hx : IsAlgebraic (base d s) (taylorAt d.x s))
    (hp : Transcendental (tilt d s) (taylorAt d.pD s)) :
    ∃ (o : ℂ⸨X⸩ → ℚ) (a b : ℂ⸨X⸩), BoundedLine d s o a b := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  obtain ⟨o, a, b, hra, hrb, l⟩ := line_at_pole h hx hp
  exact ⟨o, a, b, l, hra, hrb, l.rate_A, l.rate_W, l.rate_H⟩

end QS.IndependentClock
