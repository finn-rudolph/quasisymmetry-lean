module

public import QS.Defs.PressureGerms
public import QS.Proofs.QuarticExampleGeometry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp

/-! Regularity on the whole conic, including the turns. -/

public section

namespace QS.CubicExample

open scoped ContDiff
open QuarticExample

variable {d : PressureData} {a A w : ℝ}

theorem analytic (hr : d.RegularOn Set.univ) (hc : d.HasConicOn Set.univ a A w 0) :
    d.AnalyticOn Set.univ := by
  obtain ⟨_, hA, _, _, h⟩ := hc
  have he : d.kSq = K A w := by
    funext l
    rw [(h l (Set.mem_univ _)).1, sub_zero, K]
  have hp (l : ℝ) : 0 < d.k l := hr.positive l (Set.mem_univ _)
  have he' : d.k = fun l => Real.sqrt (K A w l) := by
    funext l
    rw [← he, PressureData.kSq, Real.sqrt_sq (hp l).le]
  have hK : ContDiff ℝ ω (K A w) := by unfold K; fun_prop
  have hk : ContDiff ℝ ω d.k := he' ▸ hK.sqrt (fun l => (K_pos hA w l).ne')
  refine ⟨hk.analyticOnNhd, ?_, ?_⟩
  · have ht : d.τ = fun l => d.profiles.I₂ + (1-a)*A*w - w / K A w l := by
      funext l
      rw [(h l (Set.mem_univ _)).2.2, he]
    rw [ht]
    exact (contDiff_const.sub (contDiff_const.div hK (fun l => (K_pos hA w l).ne'))).analyticOnNhd
  · have hs : d.σ = fun l => (deriv d.k l / d.k l) / w :=
      funext fun l => (h l (Set.mem_univ _)).2.1
    rw [hs]
    have hd : ContDiff ℝ ω (deriv d.k) := ContDiff.deriv' (by simpa using hk)
    exact ((hd.div hk (fun l => (hp l).ne')).div_const w).analyticOnNhd

theorem full_zero (hc : d.HasConicOn Set.univ 1 A w 0) (l : ℝ) : d.Gc l = 0 := by
  obtain ⟨_, _, hw, hn, h⟩ := hc
  rw [PressureData.Gc, PressureData.pD, PressureData.x, PressureData.Yc,
    (h l (Set.mem_univ _)).2.1, (h l (Set.mem_univ _)).2.2, hn, one_mul, neg_mul,
    mul_div_cancel₀ _ hw]
  ring

end QS.CubicExample
