module

public import QS.Lib.ParticularPlaceCurve
import QS.Lib.PressureRowModelVars
import QS.Lib.TaylorFieldAnalytic
import QS.Lib.TaylorFieldReal
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

/-! Transfer from the hypotheses of `ParticularPlaces` to the differential field of the
eight lower germs. Analyticity is used to rule out a constant curvature
germ at the center. In particular the center may be a turn. -/

public section

namespace QS.PressurePlace

open TaylorField Pressure PressureRowModel
open scoped LaurentSeries ContDiff Topology

variable {d : PressureData} {U : Set ℝ} {s : ℝ}

theorem taylor_eq (f : ℝ → ℝ) (s : ℝ) : taylorAt f s = realToLaurent (taylorSeries f s) := by
  rw [realToLaurent_apply]
  unfold taylorAt
  rfl

theorem taylor_deriv (f : ℝ → ℝ) (s : ℝ) : D (taylorAt f s) = taylorAt (deriv f) s := by
  rw [taylor_eq, taylor_eq, D, derivative_realToLaurent, taylorSeries_deriv]

theorem taylor_congr {f g : ℝ → ℝ} (h : ∀ᶠ z in 𝓝 s, f z = g z) :
    taylorAt f s = taylorAt g s := by rw [taylor_eq, taylor_eq, taylorSeries_congr h]

theorem taylor_add {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    taylorAt (fun z => f z + g z) s = taylorAt f s + taylorAt g s := by
  rw [taylor_eq, taylorSeries_add hf hg, map_add, taylor_eq, taylor_eq]

theorem taylor_sub {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    taylorAt (fun z => f z - g z) s = taylorAt f s - taylorAt g s := by
  rw [taylor_eq, taylorSeries_sub hf hg, map_sub, taylor_eq, taylor_eq]

theorem taylor_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    taylorAt (fun z => f z * g z) s = taylorAt f s * taylorAt g s := by
  rw [taylor_eq, taylorSeries_mul hf hg, map_mul, taylor_eq, taylor_eq]

theorem taylor_pow {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f s) (j : ℕ) :
    taylorAt (fun z => f z ^ j) s = taylorAt f s ^ j := by
  rw [taylor_eq, taylorSeries_pow hf, map_pow, taylor_eq]

theorem taylor_const (a s : ℝ) :
    taylorAt (fun _ => a) s = algebraMap ℂ ℂ⸨X⸩ (a : ℂ) := by
  rw [taylor_eq, taylorSeries_const, ← PowerSeries.algebraMap_eq, realToLaurent_algebraMap, mapR]

theorem taylor_inv {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f s) (hf0 : f s ≠ 0) :
    taylorAt (fun z => (f z)⁻¹) s = (taylorAt f s)⁻¹ := by
  rw [taylor_eq, taylorSeries_inv hf hf0, realToLaurent_inv (by simpa using hf0), taylor_eq]

theorem taylor_div {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s)
    (hg0 : g s ≠ 0) : taylorAt (fun z => f z / g z) s = taylorAt f s / taylorAt g s := by
  rw [taylor_eq, taylorSeries_div hf hg hg0, map_mul, realToLaurent_inv (by simpa using hg0),
    taylor_eq, taylor_eq, div_eq_mul_inv]

theorem taylor_k (d : PressureData) (s : ℝ) : (d.coord s 0 : ℂ⸨X⸩) = taylorAt d.k s := rfl

theorem taylor_x (d : PressureData) (s : ℝ) : (d.germX s : ℂ⸨X⸩) = taylorAt d.x s := by
  change -algebraMap ℂ ℂ⸨X⸩ (d.profiles.n : ℂ) * taylorAt d.σ s = _
  unfold PressureData.x
  rw [taylor_eq, taylor_eq, taylorSeries_const_mul, map_mul, ← PowerSeries.algebraMap_eq,
    realToLaurent_algebraMap, map_neg, mapR]

theorem taylor_p (d : PressureData) (s : ℝ) : (d.coord s 2 : ℂ⸨X⸩) = taylorAt d.pD s := rfl

theorem taylor_Y (d : PressureData) (s : ℝ) : (d.coord s 3 : ℂ⸨X⸩) = taylorAt d.Yc s := rfl

theorem k_nonzero (hr : d.RegularOn U) (hs : s ∈ U) : d.coord s 0 ≠ 0 := by
  have h : (d.coord s 0 : ℂ⸨X⸩) ≠ 0 := by
    rw [taylor_k, taylor_eq]
    exact realToLaurent_ne_zero (taylorSeries_ne_zero (hr.positive s hs).ne')
  exact fun he => h (congrArg Subtype.val he)

theorem germ_motion (hu : IsPreconnected U) (hr : d.RegularOn U) (hm : d.MovesOn U)
    (ha : d.AnalyticOn U) (hs : s ∈ U) : D (d.coord s 0) ≠ 0 := by
  rw [taylor_k]
  intro h
  have he : taylorAt d.k s = taylorAt (fun _ => d.k s) s := by
    rw [taylor_const, mapC, (derivative_eq_zero_iff _).mp h]
    congr 1
    rw [taylor_eq, realToLaurent_apply, PowerSeries.coeff_coe]
    simp
  rw [taylor_eq, taylor_eq] at he
  have hzero : taylorSeries (fun t => d.k t - d.k s) s = 0 := by
    rw [taylorSeries_sub (hr.curvature.contDiffAt (hr.isOpen.mem_nhds hs)) contDiffAt_const,
      realToLaurent_injective he, sub_self]
  have hconst := eqOn_zero_of_taylorSeries_eq_zero
    (ha.1.sub (analyticOnNhd_const (v := d.k s))) hu hs hzero
  obtain ⟨a, ha', b, hb, hne⟩ := hm
  exact hne ((sub_eq_zero.mp (hconst ha')).trans (sub_eq_zero.mp (hconst hb)).symm)

theorem germ_speed (hr : d.RegularOn U) (hs : s ∈ U) :
    D (d.coord s 0) = ((d.coord s 0 * (d.coord s 2 - d.germX s) : d.germField s) : ℂ⸨X⸩) := by
  have hk := hr.curvature.contDiffAt (hr.isOpen.mem_nhds hs)
  have hp := (contDiffOn_pD hr).contDiffAt (hr.isOpen.mem_nhds hs)
  have hx := (contDiffOn_x hr).contDiffAt (hr.isOpen.mem_nhds hs)
  push_cast
  rw [taylor_k, taylor_x, taylor_p, taylor_deriv, ← taylor_sub hp hx, ← taylor_mul hk (hp.sub hx)]
  exact taylor_congr (Filter.eventually_of_mem (hr.isOpen.mem_nhds hs) fun _ ht => deriv_k_eq hr ht)

theorem germ_curve (hu : IsPreconnected U) (hr : d.RegularOn U) (hm : d.MovesOn U)
    (ha : d.AnalyticOn U) (hs : s ∈ U) (halg : d.LowerAlgebraicAt s) :
    Curve (d.germField s) (d.coord s 0) := by
  refine curve_of_adjoin (Set.finite_range (d.lowerGerm s)) rfl ?_ ?_ (germ_motion hu hr hm ha hs)
  · rintro _ ⟨i, rfl⟩
    exact halg i
  · rw [germ_speed hr hs]
    exact Subtype.property _

theorem norm_zero (d : PressureData) (s : ℝ)
    (h : d.coord s 2 ^ 2 + d.coord s 3 ^ 2 = 0) :
    d.coord s 2 = 0 ∧ d.coord s 3 = 0 := by
  have he : ((d.coord s 2 ^ 2 + d.coord s 3 ^ 2 : d.germField s) : ℂ⸨X⸩) = 0 :=
    congrArg Subtype.val h
  push_cast at he
  rw [taylor_p, taylor_Y, taylor_eq, taylor_eq] at he
  obtain ⟨hp, hy⟩ := of_not_not (fun hne => realToLaurent_sq_add_sq_ne_zero hne he)
  constructor
  · apply Subtype.ext
    rw [taylor_p, taylor_eq, hp, map_zero]
    rfl
  · apply Subtype.ext
    rw [taylor_Y, taylor_eq, hy, map_zero]
    rfl

end QS.PressurePlace
