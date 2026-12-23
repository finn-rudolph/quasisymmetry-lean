module

public import QS.Proofs.CoreZeroAccept
import QS.Proofs.AngularDefectFlow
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

/-! From local PDE bounds to support records, uniformly in phase. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


variable {b} {t v r C ε : ℝ} {i : Bool} {x : E3} {V W : Set E3}

theorem lift_face (hx : x ∈ b.face i v) (u : ℝ) : b.Φ u x ∈ b.face i v := by
  have a := b.core.extended.regular
  have ex : b.X (b.Φ u x) = b.X x := by unfold X invF; rw [a.strength_invariant _ hx.1.1]
  refine ⟨⟨a.action.mem hx.1.1 u, (a.label_invariant _ hx.1.1 u).trans hx.1.2⟩,?_⟩
  have e : b.side i (b.Φ u x) = b.side i x := by cases i <;> simp [side,ex]
  exact e.trans hx.2

theorem Layer.test (d : b.Layer t C) (hw : b.Ready W) (hv : v ∈ b.I) (hl : v ≤ t)
    (ha : b.a v ≠ 0) (hx : x ∈ b.face i v) (hm : x ∈ V ∩ W) (hr : v < r)
    (h : b.Accept C ε v x) : b.TestAt V r (32*C) ε x := by
  have he := d.normal_eq hw hv hl hx (hw.within hm.2)
  have ht := b.solid_inc hl (b.level_solid v hx.1)
  refine ⟨hm.1,⟨hx.1.1,show b.a (b.s x) ≠ 0 by rw [hx.1.2]; exact ha⟩,(d.estimates _ ht).1, hx.1.2.trans_lt hr,
    h.small,?_,?_⟩
  · rw [he]; exact h.steep
  rw [he]
  exact lt_of_mul_lt_mul_right ((d.slope_bound hv hl ha hx).trans_lt h.slope)
    (d.width_pos hv hl).le

theorem Layer.records (d : b.Layer t C) (hw : b.Ready W) (hn : b.NoShell r) (hr : t ≤ r) :
    b.Records r := by
  have cp := d.pos
  refine ⟨32*C,by positivity,fun V op around ε he => ?_⟩
  let N := 1 + C*C / ε
  have hn' : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  have p := zero_lt_one.trans_le hn'
  have n : C*C ≤ N*ε := (div_le_iff₀ he).mp (le_add_of_nonneg_left zero_le_one)
  let M := 16 * (16 * C * N) * C
  have mp : 0 < M := by unfold M; positivity
  obtain ⟨u,hu,sub⟩ := b.fill.shrinking (V ∩ W) (op.inter hw.open_fit)
    (subset_inter around hw.around)
  obtain ⟨w,hw',width⟩ := b.small_width (one_div_pos.mpr mp)
  let l := min (min u w) t
  have label : l ∈ b.I := PrimitiveRank.min_mem_of_mem
    (PrimitiveRank.min_mem_of_mem hu hw') d.label
  have le : l ≤ t := min_le_right _ _
  have layered := d.restrict label le
  have hlt := le.trans hr
  have thin (q) (h : q ∈ (b.env l).labels) : M * b.width q ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ mp).mp
      (width q h.1 (le_trans h.2 ((min_le_left _ _).trans (min_le_right _ _)))).le
  obtain ⟨i,v,choice⟩ := (layered.data hn hlt).choose hn' thin
  have vl : v ≤ l := choice.label.2
  obtain ⟨q,hq,hqv,ha,all⟩ := hn.before choice.label.1 (vl.trans hlt)
    (layered.earlier hn' n choice)
  have ql := hqv.le.trans vl
  obtain ⟨x,hx⟩ := layered.faces hq ql i
  refine ⟨x,hx.1.1,face_peak hq hx,fun a _ => ?_⟩
  have h := lift_face hx a
  have qu : q ≤ u := ql.trans ((min_le_left _ _).trans (min_le_left _ _))
  exact layered.test hw hq ql ha h (sub (b.solid_inc qu (b.level_solid q h.1)))
    (hqv.trans_le (vl.trans hlt)) (all _ h)

end

end QS.CoreZero.Background
