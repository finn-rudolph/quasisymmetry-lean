module

public import QS.Lib.IndependentClockExclusionJetStrip

/-! Test the first possible genuinely new coefficient of three series,
clipping its order at a prescribed rational endpoint. -/

public section

namespace QS.ClockExclusion

open ActiveClock MomentField

variable {u : Site} {a b g : Ser} {r n : ℚ}

theorem test_order (hr : r < n) (ha : Higher u.o a r)
    (hb : Higher u.o b r) (hg : Higher u.o g r) :
    ∃ s : ℚ, r < s ∧ s ≤ n ∧ OrdGe u.o a s ∧ OrdGe u.o b s ∧ OrdGe u.o g s ∧
      (Higher u.o a s → Higher u.o b s → Higher u.o g s → s = n) := by
  classical
  let f (x : Ser) := if x = 0 then n else u.o x
  have low {x : Ser} {y : ℚ} (hy : y < n) (hh : Higher u.o x y) : y < f x := by
    unfold f
    split
    · exact hy
    next hn => exact hh.resolve_left hn
  have ge {x : Ser} {s : ℚ} (hh : s ≤ f x) : OrdGe u.o x s := by
    by_cases hx : x = 0
    · exact .inl hx
    exact .inr (by simpa only [f,ite_eq_right hx] using hh)
  let s := min n (min (f a) (min (f b) (f g)))
  have he : s ≤ n ∧ s ≤ f a ∧ s ≤ f b ∧ s ≤ f g := by
    exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨s,lt_min hr (lt_min (low hr ha) (lt_min (low hr hb) (low hr hg))),he.1,ge he.2.1,
    ge he.2.2.1,ge he.2.2.2,?_⟩
  intro h₁ h₂ h₃
  by_contra hn
  have hs := lt_of_le_of_ne he.1 hn
  exact lt_irrefl s (lt_min hs (lt_min (low hs h₁) (lt_min (low hs h₂) (low hs h₃))))

end QS.ClockExclusion
