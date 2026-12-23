module

public import QS.Proofs.CoreZeroOutward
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

/-! The limiting face from earlier leaves, and the extrema used on it. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


def val (i : Bool) (v : ℝ) := sSup ((fun x => |b.Jbar x|) '' b.face i v)
def grad (i : Bool) (v : ℝ) := sSup (b.steepness '' b.face i v)
def big (i : Bool) (v : ℝ) := sSup (size b.Ψ '' b.slow i v)
def little (i : Bool) (v : ℝ) := sInf (b.sensitivity '' b.slow i v)
def env (t : ℝ) : Envelope :=
  ⟨b.I ∩ Iic t, b.radius, b.width, b.val, b.grad, b.big, b.little⟩

variable {b} {t v : ℝ} {i : Bool} {x : E3}

theorem cont_normD {f : E3 → ℝ} {U : Set E3} (op : IsOpen U) (h : ContDiffOn ℝ ∞ f U)
    (hx : x ∈ U) : ContinuousAt (fun y => ‖fderiv ℝ f y‖) x :=
  ((h.contDiffAt (op.mem_nhds hx)).fderiv_right (m := 1) (by simp)).continuousAt.norm

theorem cont_rate (hx : x ∈ b.off) : ContinuousAt b.rate x :=
  (cont_normD b.fill.equilibrium.isOpen b.sx hx.1).div
    (cont_normD b.off_open b.fill.label.smooth hx) (ds_pos hx).ne'

theorem Disk.cont_steep (d : b.Disk t) (hx : x ∈ b.solid t) :
    ContinuousAt b.steepness x :=
  (cont_normD b.fill.equilibrium.isOpen b.core.extended.primitive.smooth (b.solid_sub _ hx)).div
    (cont_normD b.fill.equilibrium.isOpen b.sx (b.solid_sub _ hx)) (d.dx_pos hx).ne'

theorem Disk.cont_sens (d : b.Disk t) (hx : x ∈ b.solid t) :
    ContinuousAt b.sensitivity x :=
  (cont_normD b.fill.equilibrium.isOpen b.sj (b.solid_sub _ hx)).div
    (cont_normD b.fill.equilibrium.isOpen b.sx (b.solid_sub _ hx)) (d.dx_pos hx).ne'

theorem Disk.slow_face (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) (i : Bool) :
    (b.slow i v).Nonempty ∧ IsCompact (b.slow i v) := by
  have hc := b.face_compact hv i
  have h : ContinuousOn b.rate (b.face i v) :=
    fun _ hx => (cont_rate hx.1.1).continuousWithinAt
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn (d.faces hv hl i) h
  refine ⟨⟨z,hz,hm⟩,?_⟩
  have he : b.slow i v = b.face i v ∩ b.rate ⁻¹' Iic (b.rate z) := by
    ext y
    exact ⟨fun hp => ⟨hp.1,hp.2 hz⟩,fun hp => ⟨hp.1,fun _ hy => le_trans hp.2 (hm hy)⟩⟩
  rw [he]
  exact hc.of_isClosed_subset (h.preimage_isClosed_of_isClosed hc.isClosed isClosed_Iic)
    inter_subset_left

theorem dpsi_face (hx : x ∈ b.level v) :
    ‖fderiv ℝ b.Ψ x‖ = |b.a v| * ‖fderiv ℝ b.s x‖ := by
  have e : fderiv ℝ b.Ψ x = b.a v • fderiv ℝ b.s x := by
    ext w
    rw [smul_apply,smul_eq_mul,fderiv_primitive_eq b.core.extended.regular hx.1,hx.2]
  rw [e,norm_smul,Real.norm_eq_abs]

theorem steep_eq (hx : x ∈ b.level v) :
    b.steepness x = |b.a v| / b.rate x := by
  rw [steepness, dpsi_face hx, rate, div_div_eq_mul_div]

theorem Disk.slow_grad (d : b.Disk t) (hl : v ≤ t) (hx : x ∈ b.slow i v) :
    IsMaxOn b.steepness (b.face i v) x ∧ b.steepness x = b.grad i v := by
  have h : IsMaxOn b.steepness (b.face i v) x := by
    intro y hy
    change b.steepness y ≤ b.steepness x
    rw [steep_eq hy.1, steep_eq hx.1.1]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (d.rate_pos hl hx.1.1) (hx.2 hy)
  have g : IsGreatest (b.steepness '' b.face i v) (b.steepness x) :=
    ⟨mem_image_of_mem _ hx.1,by rintro _ ⟨_,hy,rfl⟩; exact h hy⟩
  exact ⟨h,g.csSup_eq.symm⟩

theorem Disk.grad_upper (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) (hx : x ∈ b.face i v) :
    b.steepness x ≤ b.grad i v := by
  obtain ⟨_,hh⟩ := (d.slow_face hv hl i).1
  obtain ⟨hm,he⟩ := d.slow_grad hl hh
  exact (hm hx).trans_eq he

theorem Disk.little_min (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) (i : Bool) :
    ∃ x ∈ b.slow i v, IsMinOn b.sensitivity (b.slow i v) x ∧ b.sensitivity x = b.little i v := by
  obtain ⟨ne,hc⟩ := d.slow_face hv hl i
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn ne
    (fun _ hy => (d.cont_sens (b.solid_inc hl (b.level_solid v hy.1.1))).continuousWithinAt)
  have g : IsLeast (b.sensitivity '' b.slow i v) (b.sensitivity x) :=
    ⟨mem_image_of_mem _ hx,by rintro _ ⟨_,hy,rfl⟩; exact hm hy⟩
  exact ⟨x,hx,hm,g.csInf_eq.symm⟩

theorem Disk.big_max (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) (i : Bool) :
    ∃ x ∈ b.slow i v, IsMaxOn (size b.Ψ) (b.slow i v) x ∧ size b.Ψ x = b.big i v := by
  obtain ⟨ne,hc⟩ := d.slow_face hv hl i
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ne
    (fun _ hy => (cont_size (b := b) hy.1.1.1.1).continuousWithinAt)
  have g : IsGreatest (size b.Ψ '' b.slow i v) (size b.Ψ x) :=
    ⟨mem_image_of_mem _ hx,by rintro _ ⟨_,hy,rfl⟩; exact hm hy⟩
  exact ⟨x,hx,hm,g.csSup_eq.symm⟩

end

end QS.CoreZero.Background
