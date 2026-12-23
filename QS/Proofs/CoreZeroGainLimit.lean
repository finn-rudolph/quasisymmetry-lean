module

public import QS.Proofs.CoreZeroGainReturn
public import QS.Proofs.CoreZeroGainMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The sum of the measured low jets after normalization, uniformly
on the entire period, and its unnormalized period norm. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics CoreVariation Background

noncomputable section

theorem sumSmall {ι : Type} (s : Finset ι) {f : ι → Signal}
    (h : ∀ i ∈ s, Small (f i)) : Small (fun v => ∑ i ∈ s, f i v) := by
  unfold Small
  simpa only [Finset.sum_const_zero] using
    (show Tendsto (fun v => ∑ i ∈ s, f i v) sweep (𝓝 (∑ _i ∈ s, (0:ℝ))) from
      tendsto_finsetSum _ h)

namespace Patch.Travel

variable {c : Patch} (a : c.Travel)

theorem jets_small (b : a.Fitted 13) (e : a.Defect 11) :
    Small (fun v => |a.scale v.1| * c.b.jetOrbit 4 (a.z v.1) v.2) := by
  simp only [jetOrbit,jets,jetNorm,Finset.mul_sum]
  apply sumSmall
  intro n hn
  apply sumSmall
  intro l _
  apply sumSmall
  intro k _
  have le : (List.ofFn l).length ≤ 4 := by
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have h : Tendsto (a.value (cartList (List.ofFn l) (c.UVrow k))) sweep (𝓝 0) :=
    (a.lowUV b e k).val _ le
  apply Tendsto.congr' _ (show Small (fun v => |a.value (cartList (List.ofFn l)
    (c.UVrow k)) v|) from by simpa only [Small,abs_zero] using h.abs)
  filter_upwards [a.track.mem] with v hv
  rw [value,abs_mul,c.frozen_carts (c.sUVrow k) _ hv]
  rfl

theorem scale_limit (b : a.Fitted 13) (e : a.Defect 11) :
    Tendsto (fun i => |a.scale i| * c.b.M 4 (a.z i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let K := Orbit.length (fun _ => 1)
  have n : 0 ≤ K := Orbit.pos _
  have k : 0 < 1+K := by positivity
  let d := ε/(1+K)
  have p : 0 < d := div_pos he k
  filter_upwards [(a.jets_small b e).event p,
    a.conv.eventually (c.hw.open_fit.mem_nhds (c.hw.around a.onCore))] with i hi hz
  let f := c.b.jetOrbit 4 (a.z i)
  have s := (c.hw.continuous_jet hz 4).continuousOn (s := Orbit.time)
  have u : Orbit.length (fun t => a.scale i * f t) ≤ Orbit.length (fun _ => d*1) := by
    refine Orbit.mono (continuousOn_const.mul s) continuousOn_const ?_
    intro t ht
    have l : 0 ≤ f t := jetNorm_nonneg _
    rw [abs_mul,abs_of_nonneg l,mul_one]
    exact (le_abs_self _).trans (hi t ht)
  rw [Orbit.scale,Orbit.scale,abs_of_pos p] at u
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (abs_nonneg (a.scale i)) (show 0 ≤ c.b.M 4 (a.z i) from Real.sqrt_nonneg _))]
  refine u.trans_lt ?_
  change ε/(1+K)*K < ε
  rw [div_mul_eq_mul_div,div_lt_iff₀ k]
  linarith

end Patch.Travel
end
end QS.CoreZero.Cylinder
