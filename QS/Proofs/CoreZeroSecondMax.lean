module

public import QS.Proofs.CoreZeroRay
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

/-! A positive maximum of the squared score divided by width. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


def objective (K : ℝ) (p : ℝ × E3) :=
  (|b.Jbar p.2| + K * b.steepness p.2)^2 / b.width p.1

variable {b} {t r u v C K D : ℝ} {i : Bool} {x : E3}

theorem Disk.obj_cont (d : b.Disk t) (i : Bool) (hu : u ∈ b.I) (K : ℝ) :
    ContinuousOn (b.objective K) (b.slices i u t) := by
  have cj : ContinuousOn (b.Jbar ∘ Prod.snd) (b.slices i u t) :=
    b.sj.continuousOn.comp continuousOn_snd fun _ h => h.2.1.1.1
  have cw : ContinuousOn (b.width ∘ Prod.fst) (b.slices i u t) :=
    d.cont_width.comp continuousOn_fst (fun _ h => ⟨between hu d.label h.1,h.1.2⟩)
  exact ((cj.abs.add (continuousOn_const.mul (d.cont_steep_slices i u))).pow 2).div cw
    fun _ h => (d.width_pos (between hu d.label h.1) h.1.2).ne'

theorem Disk.obj_small (d : b.Disk t) (sq : b.Squeeze u D) (hd : 0 < D) (hu : t < u)
    (hz : ∀ x ∈ b.Γ, b.Jbar x = 0) {H : ℝ} (hh : 0 < H)
    (hg : ∀ i v, v ∈ b.I → v ≤ t → b.grad i v ≤ H * b.width v)
    (i : Bool) (hk : 1 ≤ K) (ε : ℝ) (he : 0 < ε) :
    ∃ l ∈ b.I, ∀ q ∈ b.I, q < l → q ≤ t → ∀ y ∈ b.face i q, b.objective K (q,y) ≤ ε := by
  obtain ⟨M,hm,v,hv,e⟩ := d.current_linear sq hd hu hz
  let L := M + K * H
  have kp := zero_lt_one.trans_le hk
  have lp : 0 < L := by unfold L; positivity
  obtain ⟨w,hw,a⟩ := b.small_width (show 0 < ε / L^2 by positivity)
  refine ⟨_,PrimitiveRank.min_mem_of_mem hv hw,fun q hq hl ht y hy => ?_⟩
  have pw := d.width_pos hq ht
  have wy := (d.grad_upper hq ht hy).trans (hg _ _ hq ht)
  have s : |b.Jbar y| + K * b.steepness y ≤ L * b.width q := by
    rw [show L = M + K * H from rfl,add_mul,mul_assoc]
    exact add_le_add (e q hq (hl.le.trans (min_le_left _ _)) ht y hy.1)
      (mul_le_mul_of_nonneg_left wy kp.le)
  have nn : 0 ≤ |b.Jbar y| + K * b.steepness y := by unfold steepness; positivity
  have bnd := (lt_div_iff₀ (by positivity : 0 < L^2)).mp
    (a q hq (hl.le.trans (min_le_right _ _)))
  apply (div_le_iff₀ pw).mpr
  exact (pow_le_pow_left₀ nn s 2).trans
    ((show (L * b.width q)^2 = b.width q * L^2 * b.width q by ring).trans_le
      (mul_le_mul_of_nonneg_right bnd.le pw.le))

theorem Disk.single_max (d : b.Disk t) (sq : b.Squeeze u D) (hd : 0 < D) (hu : t < u)
    (hz : ∀ x ∈ b.Γ, b.Jbar x = 0) (hn : b.NoShell r) (hr : t ≤ r)
    {H : ℝ} (hh : 0 < H) (hg : ∀ i v, v ∈ b.I → v ≤ t → b.grad i v ≤ H * b.width v)
    (i : Bool) (hk : 1 ≤ K) :
    ∃ v ∈ b.I, v ≤ t ∧ 0 < (b.env t).score K i v ∧
      ∀ q ∈ b.I, q ≤ t → ((b.env t).score K i q)^2 / b.width q ≤
        ((b.env t).score K i v)^2 / b.width v := by
  have kp := zero_lt_one.trans_le hk
  obtain ⟨v,hv,ht,x,hx,hp⟩ := d.any_live i hn hr
  have p : 0 < b.objective K (v,x) :=
    div_pos (pow_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos kp hp)) _)
      (d.width_pos hv ht)
  obtain ⟨l,hl,ht',y,hy,yp,hm⟩ := d.maximize i (b.objective K)
    (fun _ h => d.obj_cont i h K) ⟨_,hv,ht,x,hx,p⟩ (d.obj_small sq hd hu hz hh hg i hk)
  have sy : |b.Jbar y| + K * b.steepness y ≤ (b.env t).score K i l :=
    add_le_add (sq.face_eq hl (ht'.trans_lt hu) hy).le
      (mul_le_mul_of_nonneg_left (d.grad_upper hl ht' hy) kp.le)
  have nn : 0 ≤ |b.Jbar y| + K * b.steepness y := by unfold steepness; positivity
  have nz : 0 < |b.Jbar y| + K * b.steepness y := by
    apply lt_of_le_of_ne nn
    intro he
    simp [objective,← he] at yp
  refine ⟨l,hl,ht',nz.trans_le sy,fun q hq hqt => ?_⟩
  obtain ⟨z,hz'⟩ := (d.slow_face hq hqt i).1
  have eq : ((b.env t).score K i q)^2 / b.width q = b.objective K (q,z) := by
    change (b.val i q + K * b.grad i q)^2 / _ = _
    rw [← sq.face_eq hq (hqt.trans_lt hu) hz'.1,← (d.slow_grad hqt hz').2]
    rfl
  exact eq.trans_le ((hm q hq hqt _ hz'.1).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ nn sy 2) (d.width_pos hl ht').le))

theorem Disk.second (d : b.Disk t) (sq : b.Squeeze u D) (hd : 0 < D) (hu : t < u)
    (hz : ∀ x ∈ b.Γ, b.Jbar x = 0) (hn : b.NoShell r) (hr : t ≤ r)
    (bar : b.Barriers t C) (hc : 0 < C) (hk : 1 ≤ K) :
    ∃ i v, v ∈ (b.env t).labels ∧ 0 < (b.env t).score K i v ∧
      ∀ l q, q ∈ (b.env t).labels → ((b.env t).score K l q)^2 * b.width v ≤
        ((b.env t).score K i v)^2 * b.width q := by
  obtain ⟨H,hh,hg⟩ := d.grad_linear hn hr sq hu bar hc
  choose v hv hl hp hm using fun i => d.single_max sq hd hu hz hn hr hh hg i hk
  let f := fun i => ((b.env t).score K i (v i))^2 / b.width (v i)
  obtain ⟨i,hi⟩ : ∃ i, ∀ l, f l ≤ f i := by
    rcases le_total (f true) (f false) with h | h
    · exact ⟨false, by rintro (_ | _); exact le_rfl; exact h⟩
    · exact ⟨true, by rintro (_ | _); exact h; exact le_rfl⟩
  exact ⟨i,v i,⟨hv i,hl i⟩,hp i,fun l _ hq => (div_le_div_iff₀
    (d.width_pos hq.1 hq.2) (d.width_pos (hv i) (hl i))).mp ((hm l _ hq.1 hq.2).trans (hi l))⟩

end

end QS.CoreZero.Background
