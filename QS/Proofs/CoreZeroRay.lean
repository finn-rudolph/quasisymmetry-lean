module

public import QS.Proofs.CoreZeroFirstMax
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthLeaves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Width and current on the smallest leaves. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


variable {b} {t r u v C : ℝ} {i : Bool} {x : E3}

theorem abs_X_le (hv : v ∈ b.I) (hx : x ∈ b.solid v) (i : Bool) :
    |b.side i x| ≤ max (b.radius true v) (b.radius false v) := by
  have h : |b.X x| ≤ max (b.radius true v) (b.radius false v) := by
    rw [abs_eq_max_neg]
    exact max_le_max (side_le hv true hx) (side_le hv false hx)
  cases i
  · change |-b.X x| ≤ _
    rwa [abs_neg]
  exact h

theorem Disk.side_width (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t)
    (hx : x ∈ b.solid v) (i : Bool) : |b.side i x| ≤ b.width v :=
  (abs_X_le hv hx i).trans (max_le (d.rad_le hv hl _) (d.rad_le hv hl _))

theorem small_width (b : Background) {ε : ℝ} (he : 0 < ε) :
    ∃ u ∈ b.I, ∀ v ∈ b.I, v ≤ u → b.width v < ε := by
  have around : b.Γ ⊆ interior {x | |b.X x| < ε / 2} := by
    intro x hx
    have e : b.X x = 0 := side_zero hx true
    have p : |b.X x| < ε / 2 := by rw [e,abs_zero]; positivity
    exact mem_interior_iff_mem_nhds.mpr
      ((b.sx.continuousOn.continuousAt (b.fill.equilibrium.isOpen.mem_nhds
        (b.fill.axis.1 hx))).abs.eventually (gt_mem_nhds p))
  obtain ⟨u,hu,h⟩ := b.fill.shrinking _ isOpen_interior around
  refine ⟨u,hu,fun v hv hl => ?_⟩
  have le (i) : b.radius i v < ε / 2 := by
    obtain ⟨x,hx,_,e⟩ := b.side_max i hv
    have hx' : |b.X x| < ε / 2 := interior_subset (h (b.solid_inc hl hx))
    rw [← e]
    cases i
    · exact (neg_le_abs _).trans_lt hx'
    exact (le_abs_self _).trans_lt hx'
  unfold width
  linarith [le true,le false]

theorem Disk.ray (d : b.Disk t) (hx : x ∈ b.Γ) (hz : b.Jbar x = 0) :
    ∃ M, 0 < M ∧ ∃ u ∈ b.I, ∀ q ∈ b.I, q ≤ u →
      ∃ y ∈ b.level q, |b.Jbar y| ≤ M * |b.X y| := by
  have hn := d.regular x (Or.inl hx)
  obtain ⟨w,hw⟩ : ∃ w, fderiv ℝ b.X x w ≠ 0 := by
    by_contra! h
    exact hn (by ext y; exact h y)
  let A := |fderiv ℝ b.Jbar x w| + 1
  let D := |fderiv ℝ b.X x w| / 2
  have pd : 0 < D := half_pos (abs_pos.mpr hw)
  have pa : 0 < A := by unfold A; positivity
  have p {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f b.U) (h : f x = 0) :
      Tendsto (fun u : ℝ => |f (x + u • w)| / u) (𝓝[>] 0) (𝓝 |fderiv ℝ f x w|) := by
    have k := (ray_der (dif b.fill.equilibrium.isOpen hf (b.fill.axis.1 hx)) w).tendsto_slope_zero_right.abs
    refine k.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [zero_add,zero_smul,add_zero,h,sub_zero,smul_eq_mul,abs_mul,abs_inv,
      abs_of_pos (show 0 < u from hu),div_eq_mul_inv,mul_comm]
  have m := ((p b.sj hz).eventually (gt_mem_nhds
    (show |fderiv ℝ b.Jbar x w| < A by unfold A; linarith))).and
      ((p b.sx (side_zero hx true)).eventually (lt_mem_nhds
        (show D < |fderiv ℝ b.X x w| from half_lt_self (abs_pos.mpr hw))))
  have le : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      x + r • w ∉ b.Γ ∧ |b.Jbar (x + r • w)| ≤ (A/D) * |b.X (x + r • w)| := by
    filter_upwards [self_mem_nhdsWithin,m] with r hr h
    have hp : 0 < r := hr
    have p1 := (div_lt_iff₀ hp).mp h.1
    have p2 := (lt_div_iff₀ hp).mp h.2
    constructor
    · intro hΓ
      rw [show b.X (x + r • w) = 0 from side_zero hΓ true,abs_zero] at p2
      exact (mul_pos pd hp).not_gt p2
    exact p1.le.trans ((show A * r = A / D * (D * r) by field_simp).trans_le
      (mul_le_mul_of_nonneg_left p2.le (div_pos pa pd).le))
  obtain ⟨a,ha,inc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp le
  obtain ⟨r,hr,hr'⟩ := exists_between ha
  obtain ⟨u,hu,test⟩ := PrimitiveRank.leaves_meet_ray b.fill hx hr (inc ⟨hr,hr'⟩).1
  refine ⟨_,div_pos pa pd,u,hu,fun q hq hl => ?_⟩
  obtain ⟨c,hc,hy⟩ := test q hq hl
  exact ⟨_,hy,(inc ⟨hc.1,hc.2.trans hr'⟩).2⟩

theorem Disk.current_linear (d : b.Disk t) (sq : b.Squeeze r C) (hc : 0 < C)
    (hr : t < r) (hz : ∀ x ∈ b.Γ, b.Jbar x = 0) :
    ∃ M, 0 < M ∧ ∃ u ∈ b.I, ∀ q ∈ b.I, q ≤ u → q ≤ t →
      ∀ y ∈ b.level q, |b.Jbar y| ≤ M * b.width q := by
  obtain ⟨x,hx⟩ := b.core_pt
  obtain ⟨M,hm,u,hu,h⟩ := d.ray hx (hz _ hx)
  refine ⟨C * 2 + M,by positivity,u,hu,fun q hq hl hqt y hy => ?_⟩
  obtain ⟨z,hz',h1⟩ := h q hq hl
  have p : |b.X z| ≤ b.width q := d.side_width hq hqt (b.level_solid q hz') true
  have p' : |b.X y| ≤ b.width q := d.side_width hq hqt (b.level_solid q hy) true
  have e : |b.Jbar y - b.Jbar z| ≤ C * |b.X y - b.X z| :=
    sq q hq (hqt.trans_lt hr) true _ hy _ hz'
  have z1 := e.trans (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add p' p)) hc.le)
  linarith [abs_sub_abs_le_abs_sub (b.Jbar y) (b.Jbar z),
    h1.trans (mul_le_mul_of_nonneg_left p hm.le)]

end

end QS.CoreZero.Background
