module

public import QS.Proofs.CoreZeroRealize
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

/-! Comparison with a quadratic polynomial of the signed reciprocal strength. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


/-- Take origin at the current endpoint. -/
def poly (i : Bool) (v a r : ℝ) :=
  b.grad i v * (r - b.radius i v) + a/2 * (r - b.radius i v)^2

def polySlope (i : Bool) (v a r : ℝ) := b.grad i v - a * (b.radius i v - r)

def gap (i : Bool) (v a σ : ℝ) (x : E3) := σ * b.Ψ x - b.poly i v a (b.side i x)

def Below (i : Bool) (v a : ℝ) : Prop :=
  ∀ᶠ q in 𝓝[<] v, q ∈ b.I → b.grad i q ≤ b.grad i v - a * (b.radius i v - b.radius i q)

structure Compare (i : Bool) (u v a : ℝ) : Prop where
  first : u ∈ b.I
  last : v ∈ b.I
  lt : u < v
  strict : ∀ q ∈ Ico u v, b.grad i q < b.polySlope i v a (b.radius i q)

variable {b} {u t q v a A σ : ℝ} {i : Bool} {x y : E3}

theorem poly_der (b : Background) (i : Bool) (v a r : ℝ) :
    HasDerivAt (b.poly i v a) (b.polySlope i v a r) r := by
  have h := (hasDerivAt_id' r).sub_const (b.radius i v)
  have hd := (h.const_mul (b.grad i v)).add ((h.pow 2).const_mul (a/2))
  convert hd using 1
  · rfl
  unfold polySlope
  norm_num
  ring

theorem smooth_gap (b : Background) (i : Bool) (v a σ : ℝ) :
    ContDiffOn ℝ ∞ (b.gap i v a σ) b.U := by
  have h := (b.smooth_side i).sub (contDiffOn_const (c := b.radius i v))
  exact (contDiffOn_const.mul b.core.extended.primitive.smooth).sub
    ((contDiffOn_const.mul h).add (contDiffOn_const.mul (h.pow 2)))

theorem gap_der (hx : x ∈ b.U) (i : Bool) (v a σ : ℝ) :
    fderiv ℝ (b.gap i v a σ) x =
      σ • fderiv ℝ b.Ψ x - b.polySlope i v a (b.side i x) • fderiv ℝ (b.side i) x := by
  have e := (dif b.fill.equilibrium.isOpen b.core.extended.primitive.smooth hx).hasFDerivAt
  have s := (dif b.fill.equilibrium.isOpen (b.smooth_side i) hx).hasFDerivAt
  exact ((e.const_mul σ).sub ((b.poly_der i v a _).comp_hasFDerivAt x s)).fderiv

theorem Disk.grad_nonneg (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) (i : Bool) :
    0 ≤ b.grad i v := by
  obtain ⟨x,hx⟩ := (d.slow_face hv hl i).1
  rw [← (d.slow_grad hl hx).2]
  unfold steepness
  positivity

theorem Disk.compare (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) (h : b.Below i v A)
    (ha : a < A) : ∃ u, b.Compare i u v a := by
  obtain ⟨r,hr,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ((b.left_mem hv).and h)
  obtain ⟨u,hu,huv⟩ := exists_between hr
  refine ⟨u,(sub ⟨hu,huv⟩).1.1,hv,huv,fun q hq => ?_⟩
  obtain ⟨⟨hi,lt⟩,bound⟩ := sub (show q ∈ Ioo r v from ⟨hu.trans_le hq.1,hq.2⟩)
  exact (bound hi).trans_lt (sub_lt_sub_left (mul_lt_mul_of_pos_right ha
    (sub_pos.mpr (d.rad_lt hi hv hl i lt))) _)

theorem Disk.poly_mono (d : b.Disk t) (hl : v ≤ t) (h : b.Compare i u v a) :
    MonotoneOn (b.poly i v a) (Icc (b.radius i u) (b.radius i v)) := by
  have m := (d.grad_nonneg h.first (h.lt.le.trans hl) i).trans
    (h.strict u ⟨le_rfl,h.lt⟩).le
  have p (r : ℝ) (hr : r ∈ Icc (b.radius i u) (b.radius i v)) :
      0 ≤ b.polySlope i v a r := by
    rcases le_total a 0 with l | l
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg l
        (sub_nonneg.mpr hr.2)).trans (d.grad_nonneg h.last hl _))
    · exact m.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hr.1 _) l) _)
  intro r hr s hs hle
  have e : b.poly i v a s - b.poly i v a r =
      (s - r) * (b.polySlope i v a s + b.polySlope i v a r) / 2 := by
    unfold poly polySlope
    ring
  exact sub_nonneg.mp (e.ge.trans' (div_nonneg
    (mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (p s hs) (p r hr))) (by norm_num)))

theorem same_primitive (hx : x ∈ b.level q) (hy : y ∈ b.level q) : b.Ψ x = b.Ψ y := by
  obtain ⟨_,_,_,e⟩ := b.core.extended.regular.radial
  rw [e _ hx.1, e _ hy.1,hx.2,hy.2]

theorem Disk.face_gap (d : b.Disk t) (hl : v ≤ t) (h : b.Compare i u v a)
    (hq : q ∈ Icc u v) (hx : x ∈ b.level q) (hr : b.radius i u ≤ b.side i x)
    (hy : y ∈ b.face i q) (σ : ℝ) :
    b.gap i v a σ y ≤ b.gap i v a σ x := by
  have hm := between h.first h.last hq
  have p := side_le hm i (b.level_solid q hx)
  have r := b.rad_mono hm h.last i hq.2
  unfold gap
  rw [same_primitive hy.1 hx,hy.2]
  exact sub_le_sub_left (d.poly_mono hl h ⟨hr,p.trans r⟩ ⟨hr.trans p,r⟩ p) _

end

end QS.CoreZero.Background
