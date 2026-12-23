module

public import QS.Proofs.CoreZeroSecant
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

/-! The left test for the average current on a support face. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


variable {b} {t u v C : ℝ} {i : Bool} {x : E3}

theorem shift_abs {a b c s p r q C D : ℝ} (l : 0 < q) (sq : |b - c| ≤ C * |p - r|)
    (bd : |(a - b) / q| + C * |(s - p) / q - (s - r) / q| < D * ((s - r) / q)) :
    |a| ≤ |c| + D * (s - r) := by
  rw [← sub_div, sub_sub_sub_cancel_left, abs_div,abs_div,abs_of_pos l,abs_sub_comm r,
    ← mul_div_assoc,← mul_div_assoc,← add_div] at bd
  have z := (div_lt_div_iff_of_pos_right l).mp bd
  linarith [abs_sub_abs_le_abs_sub a c, abs_sub_le a b c]

theorem Disk.change (d : b.Disk t) (sq : b.Squeeze u C) (hu : t < u) (i : Bool)
    (hv : v ∈ b.I) (hl : v ≤ t) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝[<] v, q ∈ b.I ∩ Iic t ∧
      b.val i v ≤ b.val i q + (b.little i v + δ) * (b.radius i v - b.radius i q) := by
  obtain ⟨x,hx,_,es⟩ := d.little_min hv hl i
  obtain ⟨z,hz,he,hm⟩ := through hx.1.1
  have he' := sq.face_deriv hv (hl.trans_lt hu) hx.1 hz he hm
  let j := fderiv ℝ b.Jbar x (deriv z v)
  have eq : |j| = b.little i v * b.rate x := by
    have hn := ds_pos hx.1.1.1
    have pn := d.dx_pos (b.solid_inc hl (b.level_solid _ hx.1.1))
    rw [← es,sensitivity,rate,he',norm_smul,Real.norm_eq_abs]
    unfold j
    field_simp
  have dj : DifferentiableAt ℝ b.Jbar (z v) := by
    rw [he]
    exact dif b.fill.equilibrium.isOpen b.sj hx.1.1.1.1
  have der := dj.hasFDerivAt.comp_hasDerivAt v hz.hasDerivAt
  rw [he] at der
  have m := d.pace_lim hv hl hx
  have n := left_quot (section_speed hv hx.1 hz he hm).2
  have p := (left_quot der).abs.add ((tendsto_const_nhds (x := C)).mul (n.sub m).abs)
  rw [sub_self,abs_zero,mul_zero,add_zero,eq] at p
  have gt := p.eventually_lt ((tendsto_const_nhds (x := b.little i v + δ)).mul m)
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hδ) (d.rate_pos hl hx.1.1))
  filter_upwards [b.left_mem hv,hm.filter_mono nhdsWithin_le_nhds,gt] with q hq hq' h
  have qt := hq.2.le.trans hl
  obtain ⟨y,hy⟩ := d.faces hq.1 qt i
  refine ⟨⟨hq.1,qt⟩,?_⟩
  rw [← sq.face_eq hv (hl.trans_lt hu) hx.1,← sq.face_eq hq.1 (qt.trans_lt hu) hy,← hy.2]
  apply shift_abs (s := b.radius i v) (sub_pos.mpr hq.2)
    (sq q hq.1 (qt.trans_lt hu) i _ hq' _ hy.1)
  simp only [Function.comp_apply,he,pace] at h
  rw [hx.1.2] at h
  rwa [hy.2]

end

end QS.CoreZero.Background
