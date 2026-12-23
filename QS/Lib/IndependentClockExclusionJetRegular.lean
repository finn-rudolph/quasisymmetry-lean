module

public import QS.Lib.IndependentClockExclusionJetBootstrap
import QS.Lib.PressureRowModel

/-! All terms independent of the pairs in a row admit a scalar
polynomial approximation after normalizing by its weight. -/

public section

namespace QS.ClockExclusion.Frame

open ActiveClock MomentField Parameter Site TrivSqZeroExt Edge PressurePlace.Face Cert

variable {u : Site} {i : LinearSpin} (t : Frame u i)

theorem tab_zero (n : ℕ) : (t.tab 2 0 0 0 n).snd = 0 := by
  have hh (a : ℂ) (j : ℕ) : changeJet 2 a 0 0 j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [changeJet,ih,mul_zero,mul_zero,add_zero]
  have step {p : Prop} [Decidable p] {v w : DualNumber Ser} (hv : v.snd = 0) (hw : w.snd = 0) :
      (if p then v else w).snd = 0 := by split <;> assumption
  unfold tab
  refine step rfl (step rfl (step rfl (step ?_ (step ?_ rfl))))
  · rw [zero_add]; exact hh _ _
  exact hh _ _

theorem eval_zero (p : CPoly) : (eval (t.tab 2 0 0 0) p).snd = 0 := by
  let y := fun i => (t.tab 2 0 0 0 i).fst
  let f : Ser →+* DualNumber Ser := inlHom Ser Ser
  have he : (fun i => f (y i)) = t.tab 2 0 0 0 := by
    funext j
    exact TrivSqZeroExt.ext rfl (t.tab_zero j).symm
  have hv := PressureRowModel.map_eval f y p
  rw [he] at hv
  rw [← hv]
  rfl

theorem regular_pure (hi : i.stable) {p : CPoly} {d : ℕ}
    (hg : good point.w point.w d d p = true) :
    t.toParameter.Reg 2 (eval u.jets (pureRow p)*t.z^d) := by
  have h := t.zero_trial hi
  obtain ⟨_,_,hv⟩ := h.table.row h.step p hg
  have he := hv.rem
  rwa [t.eval_zero,sub_zero,zpow_natCast] at he

end QS.ClockExclusion.Frame
