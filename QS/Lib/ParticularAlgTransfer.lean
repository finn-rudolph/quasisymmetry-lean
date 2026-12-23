module

public import QS.Defs.PressureGerms
public import QS.Lib.TaylorFieldLaurent
import QS.Lib.TaylorFieldAnalytic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.FinCases

/-! Transport of algebraic dependence across an analytic arc. The two centers
may be turns. Only nonconstancy on the connected set is needed. -/

public section

namespace QS.ParticularAlg

open TaylorField LaurentSeries Filter Topology
open scoped ContDiff

variable {s t : ℝ} {J : Set ℝ} {f k : ℝ → ℝ}

/-- Identify the pressure coefficients with the real Taylor series map. -/
theorem taylor_eq (f : ℝ → ℝ) (s : ℝ) :
    Pressure.taylorAt f s = realToLaurent (taylorSeries f s) := by
  rw [Pressure.taylorAt, realToLaurent_apply]
  apply congrArg (HahnSeries.ofPowerSeries ℤ ℂ)
  ext j
  simp [coeff_taylorSeries]

theorem taylor_complex (hf : ContDiffAt ℝ ∞ f s) :
    Pressure.taylorAt f s = taylorLaurent (fun l => (f l : ℂ)) s :=
  (taylor_eq f s).trans (taylorLaurent_ofReal hf).symm

theorem taylor_deriv (f : ℝ → ℝ) (s : ℝ) :
    Pressure.taylorAt (deriv f) s = derivative ℂ (Pressure.taylorAt f s) := by
  rw [taylor_eq, taylor_eq, taylorSeries_deriv, derivative_realToLaurent]

theorem taylor_ne_zero (h : f s ≠ 0) : Pressure.taylorAt f s ≠ 0 := by
  rw [taylor_eq]
  exact realToLaurent_ne_zero (taylorSeries_ne_zero h)

theorem taylor_const (c s : ℝ) :
    Pressure.taylorAt (fun _ => c) s = algebraMap ℂ ℂ⸨X⸩ (c : ℂ) := by
  rw [taylor_eq, taylorSeries_const, realToLaurent_apply, PowerSeries.map_C,
    HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
  rfl

/-- The formal curvature is transcendental at each center, even if the
linear Taylor coefficient vanishes. -/
theorem taylor_transcendental (hj : IsPreconnected J) (hs : s ∈ J)
    (hk : AnalyticOnNhd ℝ k J) (hm : ∃ a ∈ J, ∃ b ∈ J, k a ≠ k b) :
    Transcendental ℂ (Pressure.taylorAt k s) := by
  intro halg
  have hmem := mem_algebraicClosure_iff'.mpr halg.isIntegral
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ ℂ⸨X⸩)] at hmem
  obtain ⟨c, hc⟩ := hmem
  change algebraMap ℂ ℂ⸨X⸩ c = Pressure.taylorAt k s at hc
  have hc' : c = (k s : ℂ) := by
    rw [taylor_complex (hk s hs).contDiffAt] at hc
    have h := congrArg (fun a : ℂ⸨X⸩ => a.coeff 0) hc
    simpa [coeff_zero_taylorLaurent, HahnSeries.algebraMap_apply',
      PowerSeries.algebraMap_apply] using h
  rw [hc', ← taylor_const, taylor_eq, taylor_eq] at hc
  have hz : taylorSeries (fun l => k l - k s) s = 0 := by
    rw [taylorSeries_sub (hk s hs).contDiffAt contDiffAt_const,
      realToLaurent_injective hc, sub_self]
  have hall := eqOn_zero_of_taylorSeries_eq_zero
    (f := fun l => k l - k s) (fun l hl => (hk l hl).sub analyticAt_const) hj hs hz
  obtain ⟨a, ha, b, hb, hab⟩ := hm
  exact hab ((sub_eq_zero.mp (hall ha)).trans (sub_eq_zero.mp (hall hb)).symm)

private theorem aeval_taylor_complex {ι : Type*} (F : ι → ℝ → ℂ)
    (hF : ∀ i, AnalyticAt ℝ (F i) s) (p : MvPolynomial ι ℂ) :
    MvPolynomial.aeval (fun i => taylorLaurent (F i) s) p =
      taylorLaurent (fun l => MvPolynomial.eval (fun i => F i l) p) s := by
  simp only [taylorLaurent, taylorSeries_eval p (fun i => (hF i).contDiffAt),
    MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
  congr 1

/-- A polynomial identity in any family of analytic data holds formally at
every center as soon as it holds at one. -/
theorem aeval_transfer {ι : Type*} {F : ι → ℝ → ℝ}
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) J)
    (ho : IsOpen J) (hj : IsPreconnected J) (hs : s ∈ J) (ht : t ∈ J)
    (p : MvPolynomial ι ℂ)
    (hp : MvPolynomial.aeval (fun i => Pressure.taylorAt (F i) s) p = 0) :
    MvPolynomial.aeval (fun i => Pressure.taylorAt (F i) t) p = 0 := by
  let H : ι → ℝ → ℂ := fun i l => F i l
  let g := fun l => MvPolynomial.eval (fun i => H i l) p
  have hH : ∀ l ∈ J, ∀ i, AnalyticAt ℝ (H i) l :=
    fun l hl i => (Complex.ofRealCLM.analyticAt _).comp (hF i l hl)
  have hg : AnalyticOnNhd ℝ g J := fun l hl => analyticAt_eval p (hH l hl)
  have he : ∀ l ∈ J, MvPolynomial.aeval (fun i => Pressure.taylorAt (F i) l) p =
      taylorLaurent g l := by
    intro l hl
    refine Eq.trans ?_ (aeval_taylor_complex H (hH l hl) p)
    have h : (fun i => Pressure.taylorAt (F i) l) = fun i => taylorLaurent (H i) l :=
      funext fun i => taylor_complex (hF i l hl).contDiffAt
    rw [h]
  rw [he s hs, taylorLaurent, ← map_zero (HahnSeries.ofPowerSeries ℤ ℂ)] at hp
  have hz := eqOn_zero_of_taylorSeries_eq_zero hg hj hs (HahnSeries.ofPowerSeries_injective hp)
  rw [he t ht, taylorLaurent, (taylorSeries_eq_zero_iff (hg t ht)).mpr
    (eventually_of_mem (ho.mem_nhds ht) fun _ hl => hz hl), map_zero]

/-- Germ algebraicity propagates along a connected analytic interval. -/
theorem algebraic_transfer (ho : IsOpen J) (hj : IsPreconnected J)
    (hs : s ∈ J) (ht : t ∈ J) (hk : AnalyticOnNhd ℝ k J) (hf : AnalyticOnNhd ℝ f J)
    (hm : ∃ a ∈ J, ∃ b ∈ J, k a ≠ k b)
    (h : IsAlgebraic (IntermediateField.adjoin ℂ {Pressure.taylorAt k s}) (Pressure.taylorAt f s)) :
    IsAlgebraic (IntermediateField.adjoin ℂ {Pressure.taylorAt k t}) (Pressure.taylorAt f t) := by
  let F : Fin 2 → ℝ → ℝ := ![f, k]
  let v := fun l i => Pressure.taylorAt (F i) l
  have ha : ∀ i, AnalyticOnNhd ℝ (F i) J := by
    intro i
    fin_cases i
    · exact hf
    · exact hk
  by_contra h'
  have h1 : AlgebraicIndepOn ℂ (v t) {1} := by
    unfold AlgebraicIndepOn
    rw [algebraicIndependent_unique_type_iff]
    exact taylor_transcendental hj ht hk hm
  have h2 : Transcendental (Algebra.adjoin ℂ (v t '' {1})) (v t 0) := by
    rw [Set.image_singleton, ← IntermediateField.transcendental_adjoin_iff]
    exact h'
  have ht' : AlgebraicIndependent ℂ (v t) := by
    have h3 := h1.insert h2
    have hu : (insert 0 {1} : Set (Fin 2)) = Set.univ := by
      ext i
      fin_cases i <;> simp
    rw [hu] at h3
    exact AlgebraicIndepOn.univ.mp h3
  have hs' : AlgebraicIndependent ℂ (v s) :=
    algebraicIndependent_iff.mpr fun p hp => algebraicIndependent_iff.mp ht' p
      (aeval_transfer ha ho hj hs ht p hp)
  have h0 := hs'.transcendental_adjoin (show (0 : Fin 2) ∉ ({1} : Set (Fin 2)) by simp)
  rw [Set.image_singleton, ← IntermediateField.transcendental_adjoin_iff] at h0
  exact h0 h

end QS.ParticularAlg
