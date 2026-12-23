module

public import QS.Proofs.CoreZeroApproach
import Mathlib.Analysis.Calculus.ContDiff.RCLike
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

/-! First derivatives of the radii from below. A maximizer need not be unique. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


open Asymptotics

variable {b} {t v : ℝ} {i : Bool} {x : E3}

theorem moving_step {h : ℕ → ℝ} {y : ℕ → E3}
    (hy : Tendsto y atTop (𝓝 x)) (hh : Tendsto h atTop (𝓝 0))
    (hn : ∀ᶠ n in atTop, 0 < h n) {f : E3 → ℝ} (hf : ContDiffAt ℝ ∞ f x) (w : E3) :
    Tendsto (fun n => (f (y n + h n • w) - f (y n)) / h n)
      atTop (𝓝 (fderiv ℝ f x w)) := by
  have lim : Tendsto (fun n => y n + h n • w) atTop (𝓝 x) := by
    simpa only [zero_smul,add_zero] using hy.add (hh.smul (tendsto_const_nhds (x := w)))
  have he := hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp)
  have ho := he.isLittleO.comp_tendsto (lim.prodMk_nhds hy)
  simp only [Function.comp_def, add_sub_cancel_left, map_smul, smul_eq_mul] at ho
  have hb : (fun n => h n • w) =O[atTop] h := by
    apply isBigO_of_le' (c := ‖w‖)
    intro n
    rw [norm_smul,mul_comm]
  have ht := (ho.trans_isBigO hb).tendsto_div_nhds_zero.add
    (tendsto_const_nhds (x := fderiv ℝ f x w))
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hn] with n hp
  field_simp
  ring

def pace (b : Background) (i : Bool) (v q : ℝ) :=
  (b.radius i v - b.radius i q) / (v - q)

theorem section_speed {z : ℝ → E3} (hv : v ∈ b.I) (hx : x ∈ b.face i v)
    (hz : DifferentiableAt ℝ z v) (he : z v = x) (h : ∀ᶠ q in 𝓝 v, z q ∈ b.level q) :
    fderiv ℝ b.s x (deriv z v) = 1 ∧
    HasDerivAt (b.side i ∘ z) (b.rate x) v := by
  subst x
  have d := (dif b.off_open b.fill.label.smooth hx.1.1).hasFDerivAt.comp_hasDerivAt v hz.hasDerivAt
  have e : b.s ∘ z =ᶠ[𝓝 v] id := h.mono fun _ ht => ht.2
  have u := d.unique ((hasDerivAt_id v).congr_of_eventuallyEq e)
  have ds := (dif b.fill.equilibrium.isOpen (b.smooth_side i) hx.1.1.1).hasFDerivAt.comp_hasDerivAt
    v hz.hasDerivAt
  rw [side_rate hv hx, smul_apply,smul_eq_mul,u,mul_one] at ds
  exact ⟨u, ds⟩

theorem left_quot {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a v) :
    Tendsto (fun q => (f v - f q) / (v - q)) (𝓝[<] v) (𝓝 a) := by
  refine (hasDerivAt_iff_tendsto_slope_left_right.mp h).1.congr' (Eventually.of_forall fun q => ?_)
  rw [slope_def_field, ← neg_sub (f v) (f q), ← neg_sub v q, neg_div_neg_eq]

theorem pace_upper (hv : v ∈ b.I) (hx : x ∈ b.face i v) {r : ℝ} (hr : b.rate x < r) :
    ∀ᶠ q in 𝓝[<] v, b.pace i v q < r := by
  obtain ⟨z,hz,he,h⟩ := through hx.1
  have dh := (left_quot (section_speed hv hx hz he h).2).eventually (gt_mem_nhds hr)
  filter_upwards [dh,b.left_mem hv, h.filter_mono nhdsWithin_le_nhds] with q ht hq hq'
  rw [Function.comp_apply,Function.comp_apply,he,hx.2] at ht
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sub_le_sub_left (side_le hq.1 i (b.level_solid _ hq')) _) (sub_nonneg.mpr hq.2.le)) ht

theorem Disk.pace_lower (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t)
    {q : ℕ → ℝ} {y : ℕ → E3}
    (hq : Tendsto q atTop (𝓝[<] v)) (hy : ∀ n, y n ∈ b.face i (q n))
    (hx : x ∈ b.face i v) (lim : Tendsto y atTop (𝓝 x)) {r : ℝ} (hr : r < b.rate x) :
    ∀ᶠ n in atTop, r < b.pace i v (q n) := by
  have hp := d.rate_pos hl hx.1
  obtain ⟨a,ha,ha'⟩ := exists_between ((div_lt_one hp).mpr hr)
  obtain ⟨w,ew⟩ := ds_unit hx.1.1
  let u := a • w
  have eu : fderiv ℝ b.s x u < 1 := by rw [show u = a • w from rfl,map_smul,smul_eq_mul,ew,mul_one]; exact ha'
  have gu : r < fderiv ℝ (b.side i) x u := by
    rw [side_rate hv hx, smul_apply, smul_eq_mul, show u = a • w from rfl, map_smul,
      smul_eq_mul, ew, mul_one, mul_comm]
    exact (div_lt_iff₀ hp).mp ha
  let g := fun n => v - q n
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := v)).sub
      (hq.mono_right nhdsWithin_le_nhds)
  have pg : ∀ᶠ n in atTop, 0 < g n := (hq.eventually (b.left_mem hv)).mono fun _ hn =>
    sub_pos.mpr hn.2
  have off : ∀ᶠ n in atTop, y n + g n • u ∈ b.off := by
    have p := lim.add (hg.smul (tendsto_const_nhds (x := u)))
    rw [zero_smul, add_zero] at p
    exact p.eventually (b.off_open.eventually_mem hx.1.1)
  have m := moving_step lim hg pg (b.fill.label.smooth.contDiffAt (b.off_open.mem_nhds hx.1.1)) u
  have j := moving_step lim hg pg ((b.smooth_side i).contDiffAt
    (b.fill.equilibrium.isOpen.mem_nhds hx.1.1.1)) u
  filter_upwards [off,pg,m.eventually (gt_mem_nhds eu),j.eventually (lt_mem_nhds gu)]
    with n hn ph sl jl
  have hs := (div_lt_iff₀ ph).mp sl
  rw [(hy n).1.2,one_mul] at hs
  have inside : y n + g n • u ∈ b.solid v :=
    Or.inr ⟨hn, by unfold g at hs; linarith⟩
  rw [(hy n).2] at jl
  exact lt_of_lt_of_le jl (div_le_div_of_nonneg_right
    (sub_le_sub (side_le hv i inside) le_rfl) ph.le)


theorem Disk.limiting_slow (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t)
    {q : ℕ → ℝ} {y : ℕ → E3}
    (hq : Tendsto q atTop (𝓝[<] v)) (hy : ∀ n, y n ∈ b.face i (q n))
    (hx : x ∈ b.face i v) (lim : Tendsto y atTop (𝓝 x)) :
    x ∈ b.slow i v := by
  refine ⟨hx,fun z hz => ?_⟩
  change b.rate x ≤ b.rate z
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨n,h1,h2⟩ := ((d.pace_lower hv hl hq hy hx lim hr').and
    (hq.eventually (pace_upper hv hz hr))).exists
  exact h1.not_ge h2.le

theorem Disk.pace_lim (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) (hx : x ∈ b.slow i v) :
    Tendsto (b.pace i v) (𝓝[<] v) (𝓝 (b.rate x)) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun _ hr => pace_upper hv hx.1 hr⟩
  have mem := (b.left_mem hv).mono fun _ h => And.intro h.1 (h.2.le.trans hl)
  have h : ∀ᶠ u in 𝓝[<] v, ∀ _ ∈ b.face i u, r < b.pace i v u := by
    apply d.transfer hv hl i nhdsWithin_le_nhds mem
    exact fun _ _ _ hq hy hz lim => d.pace_lower hv hl hq hy hz lim (hr.trans_le (hx.2 hz))
  filter_upwards [mem,h] with u hm hh
  obtain ⟨y,hy⟩ := d.faces hm.1 hm.2 i
  exact hh y hy

end

end QS.CoreZero.Background
