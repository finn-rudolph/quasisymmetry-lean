module

public import QS.Lib.IndependentClockExclusionRapidMatrix
public import QS.Lib.IndependentClockExclusionJetMin
import Mathlib.Tactic.Linarith

/-! A direct consequence of nonresonance: all ordinary derivatives
of the normalized three unknowns are bounded. No assumption of a
completed field or of series in the parameter z enters the proof. -/

public section

namespace QS.ClockExclusion.Rapid

open ActiveClock MomentField Site

variable {u : Site} (w : Rapid u)

include w in
theorem next_order {x : Ser} {n : ℕ} (hm : x ∈ u.E) (h : u.Smooth n x) :
    Higher u.o (nth (n+1) x) (-1) := by
  have he := u.principal (nth_mem hm n) (h _ le_rfl) (neg_lt_zero.mpr w.ordinary.positive)
    w.ordinary.drift w.ordinary.speed.bound
  rw [Rat.cast_zero,zero_mul,zero_mul,add_zero,zero_add] at he
  rw [nth_next]
  exact he

theorem smooth (n : ℕ) : u.Smooth n w.X ∧ u.Smooth n w.V ∧ u.Smooth n w.U := by
  induction n with
  | zero =>
    exact ⟨Smooth.base w.x_small.ge,Smooth.base w.V_bound,Smooth.base w.u_small.ge⟩
  | succ n ih =>
    obtain ⟨hx,hv,hu⟩ := ih
    obtain ⟨s,hl,hr,ha,hb,hg,he⟩ := test_order (by norm_num : (-1:ℚ) < 0)
      (next_order w w.Xm hx) (next_order w w.Vm hv) (next_order w w.Um hu)
    rcases hr.eq_or_lt with rfl|hs
    · exact ⟨hx.step ha,hv.step hb,hu.step hg⟩
    have ht : w.Trial n s (nth (n+1) w.X) (nth (n+1) w.V) (nth (n+1) w.U) :=
      ⟨hl,hs,⟨hx,show Higher u.o (w.X-0) 0 by rw [sub_zero]; exact w.x_small,ha,.inl (sub_self _)⟩,
        ⟨hv,w.initial,hb,.inl (sub_self _)⟩,
        ⟨hu,show Higher u.o (w.U-0) 0 by rw [sub_zero]; exact w.u_small,hg,.inl (sub_self _)⟩⟩
    obtain ⟨ea,eb,eg⟩ := ht.solve
    exact (hs.ne (he ea eb eg)).elim

end QS.ClockExclusion.Rapid
