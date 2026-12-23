module

public import QS.Proofs.BinormalSliceRigidityWitnessJets
import QS.Proofs.BinormalSliceRigidityWitnessFree
import QS.Proofs.RankMixedLowSlice
import QS.Lib.RankDiskFree
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Local L data for the moving wave. Integrate the tilt and the two
prescribed free derivatives. No period or spatial realization is used. -/

namespace QS.BinormalSliceRigidityWitness

open RankOne Filter
open scoped ContDiff Topology

variable {J : Set ℝ} {d : Data}

public theorem profile_inL : profile.InL := by norm_num [Profile.InL, profile]

/-- On the interval the ODE component `x` is the logarithmic derivative
used in the rank-one recurrence. -/
private theorem logarithmic {x : ℝ → ℝ} (w : Wave J d.k x d.y) :
    Wave J d.k d.L₀ d.y := by
  have hx : ∀ t ∈ J, d.L₀ t = x t := by
    intro t ht
    have hn := (w.posK t ht).ne'
    rw [Data.L₀, (w.dk t ht).deriv]
    field_simp
  refine ⟨w.op, w.conn, w.zero, w.sk, w.sx.congr hx, w.sy, w.posK, ?_, w.k0,
    (hx 0 w.zero).trans w.x0, w.y0, ?_, ?_, ?_⟩
  · intro t ht
    rw [hx t ht]
    exact w.posX t ht
  · intro t ht
    rw [hx t ht]
    exact w.dk t ht
  · intro t ht
    apply (w.dx t ht).congr_of_eventuallyEq
    filter_upwards [w.op.mem_nhds ht] with u hu using hx u hu
  · intro t ht
    rw [hx t ht]
    exact w.dy t ht

/-- Recover `v = 0, c = 1` and the strictly increasing curvature. -/
public theorem Wave.laws (w : Wave J d.k d.L₀ d.y) (t : ℝ) (ht : t ∈ J) :
    0 < deriv d.k t ∧ d.y t = 1 / (2 * d.K t) ∧
      deriv d.L₀ t = d.y t / d.K t - d.K t / 4 ∧ deriv d.y t = -d.L₀ t / d.K t := by
  have hn : d.K t ≠ 0 := (pow_pos (w.posK t ht) 2).ne'
  have hy : d.y t = 1 / (2 * d.K t) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hn)).2
    unfold Data.K
    linear_combination 2 * w.product ht
  rw [(w.dk t ht).deriv, (w.dx t ht).deriv, (w.dy t ht).deriv]
  refine ⟨mul_pos (w.posK t ht) (w.posX t ht), hy, ?_, ?_⟩
  · rw [hy, ← show d.K t = d.k t ^ 2 from rfl]
    field_simp
  · rw [hy]
    field_simp

/-- The constant energy kills `R₂₁`. The local jet evaluations of `BinormalSliceRigidity`
give the other three rows after the free column `R₃₀` has been filled. -/
private theorem lower_rows (hc : d.c = profile) (w : Wave J d.k d.L₀ d.y)
    (reg : d.RegularOn J) (ric : d.RiccatiOn J)
    (df : ∀ t ∈ J, HasDerivAt (d.f 2) (rate (d.y t)) t)
    (r30 : ∀ t ∈ J, d.row 3 0 t = 0) : d.LowerRowsOn J := by
  have hl : d.c.InL := hc.symm ▸ profile_inL
  have he : d.c.e = 0 := by rw [hc]; rfl
  have hd : d.c.d₃ = 0 := by rw [hc]; rfl
  intro t ht
  have hk : d.K t ≠ 0 := (pow_pos (w.posK t ht) 2).ne'
  have r21 : d.row 2 1 t = 0 := by
    have hE : d.energy =ᶠ[𝓝 t] fun _ => 3 / 2 := by
      filter_upwards [w.op.mem_nhds ht] with u hu using w.energy hu
    rw [RankDisk.recentered d J reg ric hl.2.1 t ht, hE.deriv_eq, hd, he, hl.2.2.1]
    simp
  obtain ⟨h20, h31, h32⟩ := wave_jets hc w (reg.free hl.2.1 2 le_rfl (by norm_num)) df t ht
  let p : J := ⟨t, ht⟩
  exact ⟨(mul_eq_zero.mp ((RankMixed.slice20 hl he hd reg ric p).trans h20)).resolve_left hk,
    r21, r30 t ht,
    (mul_eq_zero.mp ((RankMixed.slice31 hl he hd reg ric p).trans h31)).resolve_left
      (mul_ne_zero (by norm_num) hk),
    (mul_eq_zero.mp ((RankMixed.slice32 hl he hd reg ric p).trans h32)).resolve_left
      (mul_ne_zero (by norm_num) hk)⟩

/-- A local solution of all five lower equations through the prescribed
initial point. We retain the polynomial flow and both first integrals. -/
public theorem local_wave :
    ∃ (d : Data) (J : Set ℝ), d.c = profile ∧ Wave J d.k d.L₀ d.y ∧ d.s 0 = 0 ∧
      d.RegularOn J ∧ d.RiccatiOn J ∧ d.LowerRowsOn J := by
  obtain ⟨J, k, x, y, w⟩ := exists_wave
  have ss : ContDiffOn ℝ ∞ (fun t => -1 - 2 * y t / k t ^ 2) J :=
    contDiffOn_const.sub ((contDiffOn_const.mul w.sy).div (w.sk.pow 2)
      fun t ht => (pow_pos (w.posK t ht) 2).ne')
  obtain ⟨s, s0, sm, ds⟩ := primitive w.op w.conn w.zero ss
  have sr : ContDiffOn ℝ ∞ (fun t => rate (y t)) J :=
    ((contDiffOn_const.mul (w.sy.pow 3)).add
      (contDiffOn_const.mul (w.sy.pow 2))).sub (contDiffOn_const.mul w.sy)
  obtain ⟨f, -, sf, df⟩ := primitive w.op w.conn w.zero sr
  let d : Data := ⟨profile, k, y, s, fun _ => f⟩
  have reg : d.RegularOn J :=
    ⟨w.op, w.posK, w.sk, w.sy, sm, fun _ _ _ _ => sf⟩
  obtain ⟨g, sg, r30⟩ := solve_three reg rfl w.conn w.zero
  let e : Data := {d with f := fun m => if m = 3 then g else d.f m}
  have re : e.RegularOn J := by
    refine ⟨w.op, w.posK, w.sk, w.sy, sm, ?_⟩
    intro _ m _ _
    change ContDiffOn ℝ ∞ (if m = 3 then g else f) J
    split <;> assumption
  have ric : e.RiccatiOn J := by
    intro t ht
    simpa [e, d, profile, Data.K] using (ds t ht).deriv
  have hy : e.y = y := by ext; simp [Data.y, e, d, profile]
  have we : Wave J e.k e.L₀ e.y := logarithmic (x := x) (by rw [hy]; exact w)
  refine ⟨e, J, rfl, we, s0, re, ric, lower_rows rfl we re ric ?_ r30⟩
  rw [hy]
  exact df

end QS.BinormalSliceRigidityWitness
