module

public import QS.Lib.RankGaugePlane
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! A minimum in a null direction, including a possibly flat residual. -/

@[expose] public section

namespace QS.RankDisk.Gauge

open Filter Set Topology
open scoped ContDiff

noncomputable section

variable {f : ℝ → ℝ} {n : ℕ}

/-- Use the first potentially nonzero Taylor coefficient, on both half rays. -/
theorem leading (hs : Smooth f) (hz : ∀ i < n, iteratedDeriv i f 0 = 0)
    (hp : ∀ᶠ t in 𝓝 0, 0 ≤ f t) :
    0 ≤ iteratedDeriv n f 0 ∧ (Odd n → iteratedDeriv n f 0 = 0) := by
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp (show {x | ContDiffAt ℝ ∞ f x} ∈ 𝓝 0 from hs)
  let D := Metric.ball (0 : ℝ) r
  have h0 : (0 : ℝ) ∈ D := Metric.mem_ball_self hr
  have hs' : ContDiffOn ℝ n f D := fun x hx =>
    ((show ContDiffAt ℝ ∞ f x from hh hx).of_le (by simp)).contDiffWithinAt
  let c := iteratedDeriv n f 0 / n.factorial
  have he (x : ℝ) : taylorWithinEval f n D 0 x = x ^ n * c := by
    rw [taylor_within_apply, Finset.sum_range_succ]
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0,
        hz i (Finset.mem_range.mp hi), smul_zero])]
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0, smul_eq_mul]
    unfold c
    ring
  have ht := Real.taylor_tendsto (convex_ball (0 : ℝ) r) h0 hs'
  rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds h0)] at ht
  have hl : Tendsto (fun x => f x / x ^ n) (𝓝[≠] 0) (𝓝 c) := by
    have h := (ht.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).add_const c
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : x ≠ 0 := hx
    rw [he, sub_zero]
    field_simp
    ring
  have hpos : 0 ≤ c := by
    refine ge_of_tendsto (hl.mono_left (nhdsGT_le_nhdsNE _)) ?_
    filter_upwards [self_mem_nhdsWithin, hp.filter_mono nhdsWithin_le_nhds] with t ht h
    exact div_nonneg h (pow_nonneg (le_of_lt (show 0 < t from ht)) _)
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have hge := (le_div_iff₀ hn).mp hpos
  rw [zero_mul] at hge
  refine ⟨hge, fun ho => le_antisymm ?_ hge⟩
  have hneg : c ≤ 0 := by
    refine le_of_tendsto (hl.mono_left (nhdsLT_le_nhdsNE _)) ?_
    filter_upwards [self_mem_nhdsWithin, hp.filter_mono nhdsWithin_le_nhds] with t ht h
    exact div_nonpos_of_nonneg_of_nonpos h (ho.pow_neg (show t < 0 from ht)).le
  simpa using (div_le_iff₀ hn).mp hneg

theorem kernel (hs : Smooth f) (hp : ∀ᶠ t in 𝓝 0, 0 ≤ f t)
    (h0 : f 0 = 0) (h1 : deriv f 0 = 0) (h2 : iteratedDeriv 2 f 0 = 0) :
    iteratedDeriv 3 f 0 = 0 ∧ 0 ≤ iteratedDeriv 4 f 0 ∧
      (iteratedDeriv 4 f 0 = 0 → iteratedDeriv 5 f 0 = 0) := by
  have h3 := (leading (n := 3) hs (by
    intro i hi
    interval_cases i <;> simp [h0,h1,h2]) hp).2 (by decide)
  refine ⟨h3, (leading (n := 4) hs ?_ hp).1, fun h4 => (leading (n := 5) hs ?_ hp).2
    (by decide)⟩
  · intro i hi
    interval_cases i <;> simp [h0,h1,h2,h3]
  · intro i hi
    interval_cases i <;> simp [h0,h1,h2,h3,h4]

variable {H : Plane → ℝ}

def along (v : Plane) (H : Plane → ℝ) (t : ℝ) := H (t • v)

theorem line_smooth (h : Smooth H) (v : Plane) : Smooth (along v H) :=
  h.comp (g := fun t : ℝ => t • v) (Eventually.of_forall fun _ => by fun_prop) (zero_smul _ _)

theorem along_deriv (h : Smooth H) (v : Plane) :
    deriv (along v H) =ᶠ[𝓝 0] along v (part v H) := by
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.smul (continuous_const (y := v) : Continuous fun _ : ℝ => v)).tendsto 0
  filter_upwards [ht.eventually h] with t h
  have hv : HasDerivAt (fun t : ℝ => t • v) v t := by
    simpa using (hasDerivAt_id' t).smul_const v
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv).deriv

theorem along_iter (h : Smooth H) (v : Plane) (m : ℕ) :
    iteratedDeriv (m+1) (along v H) 0 = iteratedDeriv m (along v (part v H)) 0 := by
  rw [iteratedDeriv_succ', (along_deriv h v).iteratedDeriv_eq m]

theorem along_one (h : Smooth H) (v : Plane) : deriv (along v H) 0 = part v H 0 := by
  rw [(along_deriv h v).eq_of_nhds]
  simp [along]

theorem along_two (h : Smooth H) (v : Plane) :
    iteratedDeriv 2 (along v H) 0 = part v (part v H) 0 := by
  rw [along_iter h v 1, iteratedDeriv_one, along_one (h.dp v)]

theorem along_X (H : Plane → ℝ) : along X H = fun t => H (t,0) := by
  ext t
  simp [along, X]

theorem along_Y (H : Plane → ℝ) : along Y H = fun t => H (0,t) := by
  ext t
  simp [along, Y]

theorem kernel_line (h : Smooth H) (hp : ∀ᶠ z in 𝓝 0, 0 ≤ H z)
    (h0 : H 0 = 0) (hc : fderiv ℝ H 0 = 0) (v : Plane) (h2 : part v (part v H) 0 = 0) :
    iteratedDeriv 3 (along v H) 0 = 0 ∧ 0 ≤ iteratedDeriv 4 (along v H) 0 ∧
      (iteratedDeriv 4 (along v H) 0 = 0 → iteratedDeriv 5 (along v H) 0 = 0) := by
  apply kernel (line_smooth h v)
  · have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_id.smul (continuous_const (y := v) : Continuous fun _ : ℝ => v)).tendsto 0
    exact ht.eventually hp
  · simp [along,h0]
  · rw [along_one h, part, hc]; rfl
  · rwa [along_two h]

theorem jet_x (H : Plane → ℝ) (m : ℕ) :
    BoozerDisk.jet H m 0 = iteratedDeriv m (along X H) 0 / m.factorial := by
  simp [BoozerDisk.jet, along_X]

theorem jet_y (H : Plane → ℝ) (m : ℕ) :
    BoozerDisk.jet H 0 m = iteratedDeriv m (along Y H) 0 / m.factorial := by
  simp [BoozerDisk.jet, along_Y]

theorem jet_xy (h : Smooth H) (m : ℕ) :
    BoozerDisk.jet H m 1 = iteratedDeriv m (along X (part Y H)) 0 / m.factorial := by
  have he : (fun u => deriv (fun v => H (u,v)) 0) =ᶠ[𝓝 0] along X (part Y H) := by
    rw [along_X]
    have ht : Tendsto (fun u : ℝ => (u, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [ht.eventually h] with u hu
    exact (Frame.hasDerivAt_line_snd (hu.differentiableAt (by simp)).hasFDerivAt).deriv
  simp only [BoozerDisk.jet, iteratedDeriv_one, he.iteratedDeriv_eq m]
  norm_num

theorem jet_xyy (h : Smooth H) :
    2 * BoozerDisk.jet H 1 2 = part X (part Y (part Y H)) 0 := by
  have he : (fun u => iteratedDeriv 2 (fun v => H (u,v)) 0) =ᶠ[𝓝 0]
      along X (part Y (part Y H)) := by
    rw [along_X]
    have ht : Tendsto (fun u : ℝ => (u, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [ht.eventually (eventually_eventually_nhds.mpr h),
      ht.eventually (h.dp Y)] with u hu hd
    have hv : Tendsto (fun v : ℝ => (u,v)) (𝓝 0) (𝓝 (u,0)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    have hY : deriv (fun v => H (u,v)) =ᶠ[𝓝 0] fun v => part Y H (u,v) := by
      filter_upwards [hv.eventually hu] with v h
      exact (Frame.hasDerivAt_line_snd (h.differentiableAt (by simp)).hasFDerivAt).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hY.deriv_eq]
    exact (Frame.hasDerivAt_line_snd (hd.differentiableAt (by simp)).hasFDerivAt).deriv
  rw [BoozerDisk.jet, he.iteratedDeriv_eq 1, iteratedDeriv_one, along_one ((h.dp _).dp _)]
  norm_num [Nat.factorial]
  ring

end
end QS.RankDisk.Gauge
