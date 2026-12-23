module

public import QS.Defs.PressureClock
public import QS.Lib.TaylorFieldClock
public import QS.Lib.ActiveClockFieldDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! Taylor series in the pressure convention and their differential fields. -/

public section

namespace QS.ActiveClock

open Pressure TaylorField LaurentSeries IntermediateField Filter Topology
open scoped ContDiff

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {f g : ℝ → ℝ}

theorem laurentD : IsDerivative (fun x : ℂ⸨X⸩ => derivative ℂ x) :=
  ⟨map_add (derivative ℂ), TaylorField.derivative_mul⟩

theorem algebraMap_C (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]

theorem C_mem (E : IntermediateField ℂ ℂ⸨X⸩) (c : ℂ) : HahnSeries.C c ∈ E :=
  by rw [← algebraMap_C]; exact E.algebraMap_mem c

theorem D_C_mem (E : IntermediateField ℂ ℂ⸨X⸩) (c : ℂ) :
    derivative ℂ (algebraMap ℂ ℂ⸨X⸩ c) ∈ E := by
  rw [algebraMap_C, derivative_C]
  exact E.zero_mem

theorem taylor_real (f : ℝ → ℝ) (s : ℝ) :
    taylorAt f s = realToLaurent (taylorSeries f s) := rfl

theorem taylor_congr (h : f =ᶠ[𝓝 s] g) : taylorAt f s = taylorAt g s := by
  rw [taylor_real, taylor_real, taylorSeries_congr h]

theorem taylor_ne_zero (h : f s ≠ 0) : taylorAt f s ≠ 0 :=
  realToLaurent_ne_zero (taylorSeries_ne_zero h)

theorem taylor_deriv (f : ℝ → ℝ) (s : ℝ) :
    taylorAt (deriv f) s = derivative ℂ (taylorAt f s) := by
  rw [taylor_real, taylor_real, derivative_realToLaurent, taylorSeries_deriv]

theorem series_zero (f : ℝ → ℝ) (s : ℝ) : derivativeSeries f s 0 = taylorAt f s := by
  rw [derivativeSeries, iteratedDeriv_zero]

theorem series_succ (f : ℝ → ℝ) (s : ℝ) (a : ℕ) :
    derivativeSeries f s (a + 1) = derivative ℂ (derivativeSeries f s a) := by
  rw [derivativeSeries, derivativeSeries, iteratedDeriv_succ, taylor_deriv]

theorem series_mem {E : IntermediateField ℂ ℂ⸨X⸩}
    (hd : ∀ y ∈ E, derivative ℂ y ∈ E) (hf : taylorAt f s ∈ E) (a : ℕ) :
    derivativeSeries f s a ∈ E := by
  induction a with
  | zero => rwa [series_zero]
  | succ a ih => rw [series_succ]; exact hd _ ih

theorem taylor_const (c s : ℝ) :
    taylorAt (fun _ => c) s = HahnSeries.C (c : ℂ) := by
  rw [taylor_real, taylorSeries_const, realToLaurent_apply,
    PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
  rfl

theorem taylor_const_mul (c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    taylorAt (fun l => c * f l) s = HahnSeries.C (c : ℂ) * taylorAt f s := by
  rw [taylor_real, taylor_real, taylorSeries_const_mul, map_mul,
    ← taylorSeries_const c s, ← taylor_real, taylor_const]

theorem taylor_add (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    taylorAt (fun l => f l + g l) s = taylorAt f s + taylorAt g s := by
  rw [taylor_real, taylor_real, taylor_real, taylorSeries_add hf hg, map_add]

theorem taylor_sub (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    taylorAt (fun l => f l - g l) s = taylorAt f s - taylorAt g s := by
  rw [taylor_real, taylor_real, taylor_real, taylorSeries_sub hf hg, map_sub]

theorem taylor_mul (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    taylorAt (fun l => f l * g l) s = taylorAt f s * taylorAt g s := by
  rw [taylor_real, taylor_real, taylor_real, taylorSeries_mul hf hg, map_mul]

theorem taylor_pow (hf : ContDiffAt ℝ ∞ f s) (a : ℕ) :
    taylorAt (fun l => f l ^ a) s = taylorAt f s ^ a := by
  rw [taylor_real, taylor_real, taylorSeries_pow hf, map_pow]

theorem taylor_inv (hf : ContDiffAt ℝ ∞ f s) (h : f s ≠ 0) :
    taylorAt (fun l => (f l)⁻¹) s = (taylorAt f s)⁻¹ := by
  rw [taylor_real, taylor_real, taylorSeries_inv hf h, realToLaurent_inv (by simpa using h)]

theorem taylor_div (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) (h : g s ≠ 0) :
    taylorAt (fun l => f l / g l) s = taylorAt f s / taylorAt g s := by
  rw [taylor_real, taylor_real, taylor_real, taylorSeries_div hf hg h, map_mul,
    realToLaurent_inv (by simpa using h), div_eq_mul_inv]

theorem clock_D (d : PressureData) (s : ℝ) :
    derivative ℂ (d.clockAt s) =
      HahnSeries.C (Complex.I * (d.profiles.g⁻¹ : ℝ)) * d.clockAt s :=
  derivative_taylorLaurent_clock _

theorem clock_ne_zero (d : PressureData) (s : ℝ) : d.clockAt s ≠ 0 :=
  taylorLaurent_clock_ne_zero _

theorem clock_mem (d : PressureData) (s : ℝ) : d.clockAt s ∈ d.clockField s :=
  mem_adjoin_simple_self ℂ _

theorem clock_D_mem (d : PressureData) (s : ℝ) (y : ℂ⸨X⸩) (hy : y ∈ d.clockField s) :
    derivative ℂ y ∈ d.clockField s := by
  refine laurentD.adjoin_mem (S := {d.clockAt s}) le_rfl (D_C_mem _) ?_ y hy
  rintro _ rfl
  rw [clock_D]
  exact mul_mem (C_mem _ _) (clock_mem d s)

theorem clock_transcendental (hg : 0 < d.profiles.g) (s : ℝ) :
    Transcendental ℂ (d.clockAt s) := by
  intro h
  have hb := mem_algebraicClosure_iff.mpr h
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ ℂ⸨X⸩), IntermediateField.mem_bot] at hb
  obtain ⟨c, hc⟩ := hb
  have hz : derivative ℂ (d.clockAt s) = 0 := by rw [← hc, algebraMap_C, derivative_C]
  rw [clock_D] at hz
  exact mul_ne_zero (HahnSeries.C_ne_zero
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hg.ne'))))
    (clock_ne_zero d s) hz

theorem k_mem (d : PressureData) (s : ℝ) : taylorAt d.k s ∈ d.curvatureField s :=
  subset_adjoin ℂ _ ⟨0, series_zero d.k s⟩

theorem curvature_le (d : PressureData) (s : ℝ) :
    d.curvatureField s ≤ d.curvatureClockField s :=
  adjoin_le_iff.mpr ((Set.subset_insert _ _).trans (subset_adjoin ℂ _))

theorem curvature_D_mem (d : PressureData) (s : ℝ) (y : ℂ⸨X⸩)
    (hy : y ∈ d.curvatureField s) : derivative ℂ y ∈ d.curvatureField s := by
  refine laurentD.adjoin_mem (S := Set.range (derivativeSeries d.k s)) le_rfl
    (D_C_mem _) ?_ y hy
  rintro _ ⟨a, rfl⟩
  exact subset_adjoin ℂ _ ⟨a + 1, series_succ d.k s a⟩

theorem curvatureClock_D_mem (d : PressureData) (s : ℝ) (y : ℂ⸨X⸩)
    (hy : y ∈ d.curvatureClockField s) : derivative ℂ y ∈ d.curvatureClockField s := by
  refine laurentD.adjoin_mem (S := insert (d.clockAt s) (Set.range (derivativeSeries d.k s)))
    le_rfl (D_C_mem _) ?_ y hy
  rintro _ (rfl | h)
  · rw [clock_D]
    exact mul_mem (C_mem _ _) (subset_adjoin ℂ _ (Set.mem_insert _ _))
  · exact curvature_le d s (curvature_D_mem _ _ _ (subset_adjoin ℂ _ h))

theorem flat_iff_D_zero :
    (∀ a : ℕ, 0 < a → iteratedDeriv a f s = 0) ↔ derivative ℂ (taylorAt f s) = 0 := by
  rw [← taylor_deriv, taylor_real, ← map_zero realToLaurent, realToLaurent_injective.eq_iff]
  constructor
  · intro h
    ext n
    simp [← iteratedDeriv_succ', h _ (Nat.succ_pos _)]
  · intro h a ha
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have hz := congrArg (PowerSeries.coeff n) h
    rw [coeff_taylorSeries, map_zero, ← iteratedDeriv_succ'] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (by exact_mod_cast Nat.factorial_ne_zero n)

theorem nonconstant (hg : 0 < d.profiles.g)
    (hu : IsAlgebraic (d.curvatureField s) (d.clockAt s)) :
    ∃ a : ℕ, 0 < a ∧ iteratedDeriv a d.k s ≠ 0 := by
  by_contra! h
  have hk := flat_iff_D_zero.mp h
  have hbot : d.curvatureField s ≤ ⊥ := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨a, rfl⟩
    have hd : ∀ y ∈ (⊥ : IntermediateField ℂ ℂ⸨X⸩), derivative ℂ y ∈
        (⊥ : IntermediateField ℂ ℂ⸨X⸩) := by
      intro y hy
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hy
      exact D_C_mem _ c
    apply series_mem hd
    rw [(derivative_eq_zero_iff _).mp hk]
    exact C_mem _ _
  exact clock_transcendental hg s (IsAlgebraic.tower_top ℂ (algebraic_mono hbot hu))

end QS.ActiveClock
