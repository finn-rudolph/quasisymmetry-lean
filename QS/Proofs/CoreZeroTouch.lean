module

public import QS.Proofs.CoreZeroQuadratic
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

/-! The comparison function touches from below in every inward direction. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


variable {b} {u t q v a σ : ℝ} {i : Bool} {x y : E3}

theorem Disk.gap_falls (d : b.Disk t) (hl : v ≤ t) (h : b.Compare i u v a)
    (hq : q ∈ Ico u v) (hx : x ∈ b.face i q) (hs : |σ| = 1) :
    ∃ y ∈ b.slices i u v, b.gap i v a σ y.2 < b.gap i v a σ x := by
  have hi := between h.first h.last (Ico_subset_Icc_self hq)
  have lt := hq.2.le.trans hl
  have p := d.rate_pos lt hx.1
  obtain ⟨w,hw⟩ := ds_unit hx.1.1
  have e : fderiv ℝ (b.side i) x w = b.rate x := by
    rw [side_rate hi hx,smul_apply,smul_eq_mul,hw,mul_one]
  have nd : fderiv ℝ (-(b.side i)) x w < 0 := by
    rw [fderiv_neg,neg_apply,e]
    exact neg_neg_of_pos p
  have ng : fderiv ℝ (b.gap i v a σ) x w < 0 := by
    rw [gap_der hx.1.1.1,sub_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
      fderiv_primitive_eq b.core.extended.regular hx.1.1,hw,hx.1.2,hx.2,mul_one,e,sub_neg]
    have k := (d.grad_upper hi lt hx).trans_lt (h.strict q hq)
    rw [steep_eq hx.1] at k
    have z := le_abs_self (σ * b.a q)
    rw [abs_mul,hs,one_mul] at z
    exact z.trans_lt ((div_lt_iff₀ p).mp k)
  have op := b.fill.equilibrium.isOpen
  have es := ray_lt (dif op (b.smooth_side i).neg hx.1.1.1) nd
  have eg := ray_lt (dif op (b.smooth_gap i v a σ) hx.1.1.1) ng
  have hb := (b.fill.label.smooth.continuousOn.continuousAt
    (b.off_open.mem_nhds hx.1.1)).eventually (gt_mem_nhds (hx.1.2.trans_lt hq.2))
  have ray : Tendsto (fun r : ℝ => x + r • w) (𝓝[>] 0) (𝓝 x) := by
    have k : Tendsto (fun r : ℝ => x + r • w) (𝓝 0) (𝓝 (x + (0 : ℝ) • w)) :=
      (line_der x w).continuousAt
    rw [zero_smul,add_zero] at k
    exact k.mono_left nhdsWithin_le_nhds
  obtain ⟨r,hr,hg,hy,ht⟩ := (es.and (eg.and
    (ray.eventually ((b.off_open.eventually_mem hx.1.1).and hb)))).exists
  let z := x + r • w
  have hside : b.radius i q < b.side i z := by rw [← hx.2]; exact neg_lt_neg_iff.mp hr
  have qz : q < b.s z := by
    by_contra! he
    exact hside.not_ge (side_le hi i (Or.inr ⟨hy,he⟩))
  have vz : b.s z ∈ Icc u v := ⟨hq.1.trans qz.le,le_of_lt ht⟩
  obtain ⟨y,hy'⟩ := d.faces (between h.first h.last vz) (vz.2.trans hl) i
  have hu := (b.rad_mono h.first hi i hq.1).trans hside.le
  exact ⟨(b.s z,y),⟨vz,hy'⟩,(d.face_gap hl h vz ⟨hy,rfl⟩ hu hy' σ).trans_lt hg⟩

theorem Disk.touches (d : b.Disk t) (hl : v ≤ t) (h : b.Compare i u v a)
    (hx : x ∈ b.face i v) (hs : |σ| = 1) :
    ∀ᶠ y in 𝓝 x, b.s y ≤ v → b.gap i v a σ x ≤ b.gap i v a σ y := by
  have hc := (d.restrict h.last hl).slices_compact i h.first
  have ne : (b.slices i u v).Nonempty := ⟨(v,x),⟨h.lt.le,le_rfl⟩,hx⟩
  have cont : ContinuousOn (b.gap i v a σ ∘ Prod.snd) (b.slices i u v) :=
    (b.smooth_gap i v a σ).continuousOn.comp continuousOn_snd (fun _ h => h.2.1.1.1)
  obtain ⟨⟨q,p⟩,⟨hq,hp⟩,hm⟩ := hc.exists_isMinOn ne cont
  have eq : q = v := by
    apply hq.2.eq_of_not_lt
    intro lt
    obtain ⟨y,hy,bad⟩ := d.gap_falls hl h ⟨hq.1,lt⟩ hp hs
    exact bad.not_ge (hm hy)
  subst q
  have same : b.gap i v a σ x = b.gap i v a σ p := by
    unfold gap
    rw [hx.2,hp.2,same_primitive hx.1 hp.1]
  have hr := (d.rad_lt h.first h.last hl i h.lt).trans_eq hx.2.symm
  have f := b.off_open.mem_nhds hx.1.1
  filter_upwards [b.off_open.eventually_mem hx.1.1,
    (b.fill.label.smooth.continuousOn.continuousAt f).eventually
      (lt_mem_nhds (h.lt.trans_eq hx.1.2.symm)),
    ((b.smooth_side i).continuousOn.continuousAt
      (b.fill.equilibrium.isOpen.mem_nhds hx.1.1.1)).eventually (lt_mem_nhds hr)]
    with y hy hu hb hv
  have hv' : b.s y ∈ Icc u v := ⟨le_of_lt hu,hv⟩
  obtain ⟨z,hz⟩ := d.faces (between h.first h.last hv') (hv.trans hl) i
  rw [same]
  exact (hm (show (b.s y,z) ∈ b.slices i u v from ⟨hv',hz⟩)).trans
    (d.face_gap hl h hv' ⟨hy,rfl⟩ (le_of_lt hb) hz σ)

theorem Disk.flat_gap (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t)
    (hx : x ∈ b.slow i v) (a : ℝ) (hs : σ * b.a v = |b.a v|) :
    fderiv ℝ (b.gap i v a σ) x = 0 := by
  have p := d.rate_pos hl hx.1.1
  ext w
  rw [gap_der hx.1.1.1.1,sub_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    fderiv_primitive_eq b.core.extended.regular hx.1.1.1,hx.1.1.2,← mul_assoc,hs,
    side_rate hv hx.1,smul_apply,smul_eq_mul,hx.1.2,polySlope,sub_self,mul_zero,sub_zero,
    ← (d.slow_grad hl hx).2,steep_eq hx.1.1,← mul_assoc,div_mul_cancel₀ _ p.ne',
    sub_self,zero_apply]

end

end QS.CoreZero.Background
