module

public import QS.Proofs.SliceDriftAxis
public import QS.Proofs.SliceDriftForce
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Vanishing on a segment. Only the strength disk, the diagonal and
central identities, regularity, branch L, the travelling wave and the
independence of its three tests enter this step. -/

@[expose] public section

namespace QS.SliceDrift.Chart

open Filter Topology RankOne

noncomputable section

variable {d : Disk} {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} (hd : IsStrengthDisk U B p d)

theorem axis_tests
    (hind : ∀ α β γ : ℝ,
      (∀ l, α + β * d.data.s l + γ * (d.data.s l ^ 2 + (d.data.K l)⁻¹ ^ 2) = 0) →
        α = 0 ∧ β = 0 ∧ γ = 0)
    (a : Three) (ha : ∀ l, row (fun t x => sample hd.radius_pos t x (surface hd).s)
        (fun t x => sample hd.radius_pos t x (surface hd).r) 0 a l = 0) : a = 0 := by
  obtain ⟨e,f,g⟩ := hind a.1 (-2*a.2.1) a.2.2 (fun l => by
    have he := ha l
    simp only [row,sample_center hd,axis_s,axis_r] at he
    linear_combination he)
  exact Prod.ext e (Prod.ext (show a.2.1 = 0 by linarith) g)

theorem axis_wave (rows : d.HasRows) (v c : ℝ)
    (hw : ∀ l, deriv d.data.L₀ l = c * d.data.y l / d.data.K l - d.data.K l / 4 ∧
      deriv d.data.y l = -c * d.data.L₀ l / d.data.K l ∧ 2 * d.data.y l = v + c / d.data.K l)
    (hdv : (surface hd).D (scalar d v) = 0) (htv : (surface hd).T (scalar d v) = 0) (l : ℝ) :
    eval (center hd l) ((surface hd).wave (scalar d v) hdv htv).R = 0 ∧
      eval (center hd l) ((surface hd).wave (scalar d v) hdv htv).S = 0 := by
  have hz : eval (center hd l) ((surface hd).D (surface hd).z) = deriv d.data.L₀ l :=
    deriv_center hd (axis_z hd rows) l
  have hy : eval (center hd l) ((surface hd).D (surface hd).y) = deriv d.data.y l :=
    deriv_center hd (axis_y hd) l
  have hq : eval (center hd l) (surface hd).quarter = 1/4 := by
    change eval (center hd l) (scalar d (1/2) ^ 2) = 1 / 4
    rw [map_pow,eval_scalar]
    norm_num
  obtain ⟨h1,h2,h3⟩ := hw l
  simp only [Surface.wave_R,Surface.wave_S,map_add,map_sub,map_mul,map_ofNat,hz,hy,hq,
    eval_scalar,axis_y hd,axis_z hd rows,axis_w hd,h1,h2,div_eq_mul_inv]
  rw [div_eq_mul_inv] at h3
  constructor
  · linear_combination -d.data.y l*h3
  · linear_combination d.data.L₀ l*h3

include hd in
theorem vanish (rows : d.HasRows) (hL : d.data.c.InL)
    (hwave : d.data.TravellingWave)
    (hind : ∀ α β γ : ℝ,
      (∀ l, α + β * d.data.s l + γ * (d.data.s l ^ 2 + (d.data.K l)⁻¹ ^ 2) = 0) →
        α = 0 ∧ β = 0 ∧ γ = 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → d.H (0, t) = 0 := by
  obtain ⟨v,c,hw⟩ := hwave
  have hdv : (surface hd).D (scalar d v) = 0 := delta_scalar _ _
  have htv : (surface hd).T (scalar d v) = 0 := delta_scalar _ _
  have hw0 := axis_wave hd rows v c hw hdv htv
  have h : ∀ᶠ y in 𝓝 (0 : ℝ), sample hd.radius_pos y 0 (H d) = 0 :=
    (ready hd rows).vanish hdv htv
      (fun l => (sample_center hd _ l).trans (axis_size hd rows hL l))
      (fun l => (sample_center hd _ l).trans (hw0 l).1)
      (fun l => (sample_center hd _ l).trans (hw0 l).2)
      (axis_tests hd hind)
  have hh : ∀ᶠ y in 𝓝 (0 : ℝ), d.H (0,y) = 0 := by
    filter_upwards [h,(times_open d).mem_nhds (times_zero hd.radius_pos)] with y he hy
    rw [sample_eq _ _ hy,eval_H hd] at he
    exact he
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hh
  exact ⟨δ,hδ,fun y hy => hb (by simpa [Metric.mem_ball,Real.dist_eq] using hy)⟩

end

end QS.SliceDrift.Chart
