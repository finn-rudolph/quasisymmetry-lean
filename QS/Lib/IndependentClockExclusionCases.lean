module

public import QS.Lib.IndependentClockExclusionSlope
import Mathlib.Tactic.Linarith

/-! Separate a possible extra loss from the ordinary and bounded
cases *before* any straightening of the coefficient derivatives. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField LaurentSeries

variable (u : Site) {a : ℚ}

def Loss (a : ℚ) :=
  ∀ y ∈ u.E, ∀ t : ℚ, OrdGe u.o y t → OrdGe u.o (derivative ℂ y) (t-a)

structure FastSpin (a : ℚ) : Prop where
  pos : 0 < a
  moving : u.v = derivative ℂ u.x
  tilt : OrdGe u.o u.x 0
  shifted : OrdGe u.o u.p (-a)
  ne : u.Y ≠ 0
  order : u.o u.Y = -(2+a)
  loss : u.Loss a

structure Slow : Prop where
  speed : OrdGe u.o u.P 0
  tilt : OrdGe u.o u.x 0
  spin : OrdGe u.o u.Y (-2)
  loss : u.Loss 0

theorem fast_case (hv : u.v ≠ 0) (ho : u.o u.v < 0) (hp : OrdGe u.o u.P (u.o u.v)) :
    u.FastSpin (-u.o u.v) := by
  obtain ⟨hx,hy,he⟩ := u.fast hv ho
  refine ⟨neg_pos.mpr ho,(u.x_in hv).2.1,hx,?_,hy,by linarith,?_⟩
  · simpa only [neg_neg,P,sub_add_cancel] using u.ho.ge_add hp (hx.mono ho.le)
  intro y h t ht
  rw [sub_neg_eq_add]
  exact u.loss h ht ho.le (.of_eq rfl) hp

theorem cases : (∃ a, u.FastSpin a) ∨ (∃ a, u.Ordinary a) ∨ u.Slow := by
  by_cases hh : OrdGe u.o u.x 0 ∧ OrdGe u.o u.P 0
  · by_cases hv : OrdGe u.o u.v 0
    · refine .inr (.inr ⟨hh.2,hh.1,?_,?_⟩)
      · simpa using u.spin_bound (a := 0) le_rfl (by simpa using hh.1)
          (by simpa using hh.2) (by simpa using hv)
      · intro y hy t ht
        simpa using u.loss hy ht le_rfl hv hh.2
    have hl := lt_of_not_ge (mt Or.inr hv)
    exact .inl ⟨_,u.fast_case (mt Or.inl hv) hl (hh.2.mono hl.le)⟩
  obtain ⟨a,hs⟩ := scale hh
  by_cases hv : Higher u.o u.v (-a)
  · exact .inr (.inl ⟨a,u.ordinary hs hv⟩)
  have hl := le_of_not_gt (mt Or.inr hv)
  exact .inl ⟨_,u.fast_case (mt Or.inl hv) (hl.trans_lt (neg_lt_zero.mpr hs.pos))
    (hs.speed.mono hl)⟩

end QS.ClockExclusion.Site
