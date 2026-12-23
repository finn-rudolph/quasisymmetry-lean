module

public import QS.Lib.IndependentClockExclusionRows
public import QS.Lib.IndependentClockExclusionRates
public import QS.Lib.ActiveClockFieldOverX
import QS.Lib.MomentFieldValuationPole
import Mathlib.Algebra.CharP.IntermediateField

/-! Generic curvature infinity. Use the *same* Laurent field in both
dimensions. The extra coefficient x is allowed only in the independent
case, and its velocity is not assumed bounded. -/

@[expose] public section

namespace QS.ClockExclusion

open Pressure TaylorField LaurentSeries ActiveClock IndependentClock MomentField
  ActiveClock.LogOrder ActiveClock.Torsion IntermediateField

noncomputable section

abbrev Ser := LaurentSeries ℂ

/-- The finite extension in `IndependentClockDimension` with the tilt variable moved to
the coefficient field when it is independent. -/
def FiniteOver (d : PressureData) (s : ℝ) (A : IntermediateField ℂ Ser) :=
  ∃ h : A ≤ d.pairStateField s, FiniteDimensional A (extendScalars h)

def Fields (d : PressureData) (s : ℝ) :=
  FiniteOver d s (base d s) ∨
    Transcendental (base d s) (taylorAt d.x s) ∧ FiniteOver d s (tilt d s)

structure Site where
  d : PressureData
  J : Set ℝ
  s : ℝ
  data : Data d J s
  F : IntermediateField ℂ Ser
  o : Ser → ℚ
  v : Ser
  overClock : d.pairClockField s ≤ F
  shape : (F = d.pairClockField s ∧ v = 0) ∨
    (F = over (d.pairClockField s) (taylorAt d.x s) ∧
      v = derivative ℂ (taylorAt d.x s) ∧ Transcendental (base d s) (taylorAt d.x s))
  place : AtInfinity (realBase F) (taylorAt d.k s) o
  coeff : Coefficients (realBase F) (derivative ℂ) v
  finite : FiniteOver d s (over F (taylorAt d.k s))

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

theorem clock_deriv (d : PressureData) (s : ℝ) :
    IsDerivOn (realBase (d.pairClockField s)) (derivative ℂ) := by
  refine ⟨?_,fun a _ b _ => laurentD.add a b,fun a _ b _ => laurentD.mul a b,real_D⟩
  intro y hy
  refine laurentD.adjoin_mem (S := {d.pairClockAt s}) le_rfl (D_C_mem _) ?_ y hy
  rintro _ rfl
  rw [pairClock_D]
  exact mul_mem (C_mem _ _) (pairClock_mem d s)

theorem over_clock (d : PressureData) (s : ℝ) :
    over (d.pairClockField s) (taylorAt d.k s) = base d s := by
  unfold over PressureData.pairClockField
  rw [adjoin_insert_adjoin]
  rfl

theorem over_free (d : PressureData) (s : ℝ) :
    over (over (d.pairClockField s) (taylorAt d.x s)) (taylorAt d.k s) = tilt d s := by
  have hx : over (d.pairClockField s) (taylorAt d.x s) =
      adjoin ℂ {taylorAt d.x s, d.pairClockAt s} := by
    unfold over PressureData.pairClockField
    rw [adjoin_insert_adjoin]
  rw [hx,over,adjoin_insert_adjoin,Set.pair_comm (taylorAt d.x s)]
  rfl

private theorem pole (h : Data d J s) {A : IntermediateField ℂ Ser}
    (hk : Transcendental A (taylorAt d.k s)) :
    ∃ o, AtInfinity (realBase A) (taylorAt d.k s) o := by
  obtain ⟨o,ho,hb,hk'⟩ := exists_isOrder_pole hk
  exact ⟨o,ho,fun c hc hn => hb ⟨c,hc⟩ (fun e => hn (congrArg Subtype.val e)),hk',h.k_ne⟩

theorem site (h : Data d J s) (hf : Fields d s) : Nonempty Site := by
  rcases hf with hb | ⟨hx,ht⟩
  · obtain ⟨o,p⟩ := pole h h.independent
    exact ⟨d,J,s,h,d.pairClockField s,o,0,le_rfl,.inl ⟨rfl,rfl⟩,
      p,fixed (clock_deriv d s),by rwa [over_clock]⟩
  · have hk : Transcendental (over (d.pairClockField s) (taylorAt d.x s)) (taylorAt d.k s) :=
      fun ha => hx (by have he := exchange h.independent ha; rwa [over_clock] at he)
    obtain ⟨o,p⟩ := pole h hk
    refine ⟨d,J,s,h,_,o,_,le_over,.inr ⟨rfl,rfl,hx⟩,p,?_,by rwa [over_free]⟩
    rw [realBase_over]
    exact moving (clock_deriv d s) laurentD
      (show Transcendental (d.pairClockField s) (taylorAt d.x s) from
        fun ha => hx (algebraic_mono (clock_le_base d s) ha))

namespace Site

variable (u : Site)

def k := taylorAt u.d.k u.s
def x := taylorAt u.d.x u.s
def p := taylorAt u.d.pD u.s
def Y := taylorAt u.d.Yc u.s
def P := u.p - u.x
def n : Ser := HahnSeries.C (u.d.profiles.n : ℂ)
def E := u.d.pairStateField u.s
def jets := jetVars u.d u.s

theorem nz : u.n ≠ 0 := HahnSeries.C_ne_zero u.data.n_ne
theorem kn : u.k ≠ 0 := u.data.k_ne
theorem ho : IsOrder u.o := u.place.order
theorem ok : u.o u.k = -1 := u.place.pole
theorem dk : derivative ℂ u.k = u.k * u.P := D_k u.data.regular u.data.center
theorem dx : derivative ℂ u.x = u.x ^ 2 + u.n ^ 2 * (1 - (u.k ^ 4)⁻¹) +
    2 * u.n * u.Y / u.k ^ 2 := D_x u.data.regular u.data.center u.data.rows
theorem log_k : derivative ℂ u.k / u.k = u.P := by
  rw [u.dk,mul_div_cancel_left₀ _ u.kn]

theorem regular : ∀ z ∈ u.E, derivative ℂ z ∈ u.E := pairState_D_mem _ _

theorem mem : points u.d u.s ⊆ u.E :=
  (subset_adjoin ℂ _).trans (point_le_state u.d u.s)

theorem xm : u.x ∈ u.E := u.mem (by simp [x,points,coordinates])
theorem pm : u.p ∈ u.E := u.mem (by simp [p,points,coordinates])
theorem ym : u.Y ∈ u.E := u.mem (by simp [Y,points,coordinates])

private theorem alg_of_finite {L K : Type*} [Field L] [Field K] [Algebra L K]
    {B : IntermediateField L K} (hf : FiniteDimensional L B) {y : K} (hy : y ∈ B) :
    IsAlgebraic L y :=
  mem_algebraicClosure_iff.mp (le_algebraicClosure' L K (L := B)
    (fun x => IsAlgebraic.of_finite L x) hy)

theorem alg {y : Ser} (hy : y ∈ u.E) : IsAlgebraic (Extension (realBase u.F) u.k) y := by
  rw [← realBase_over]
  obtain ⟨hle,hf⟩ := u.finite
  exact alg_of_finite hf hy

theorem loss {t m : ℚ} {y : Ser} (hy : y ∈ u.E) (ht : OrdGe u.o y t)
    (hm : m ≤ 0) (hv : OrdGe u.o u.v m) (hp : OrdGe u.o u.P m) :
    OrdGe u.o (derivative ℂ y) (t+m) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  apply ClockExclusion.loss u.place laurentD u.coeff (u.alg hy) ht hm hv
  exact u.log_k.symm ▸ hp

theorem principal {t m : ℚ} {y : Ser} (hy : y ∈ u.E) (ht : OrdGe u.o y t)
    (hm : m < 0) (hv : Higher u.o u.v m) (hp : OrdGe u.o u.P m) :
    Higher u.o (derivative ℂ y + (t : Ser) * u.P * y) (t+m) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  rw [← u.log_k] at hp ⊢
  exact ClockExclusion.principal u.place laurentD u.coeff (u.alg hy) ht hm hv hp

end Site
end
end QS.ClockExclusion
