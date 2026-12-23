module

public import QS.Lib.IndependentClockExclusionPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Auxiliary order estimates independent of the row tables. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock MomentField

variable {K : Type*} [Field K] {o : K → ℚ} {r t : ℚ} {y z : K}

theorem divide (ho : IsOrder o) (hy : y ≠ 0) (hh : Higher o z r) :
    Higher o (z/y) (r-o y) := by
  by_cases hz : z = 0
  · rw [hz,zero_div]; exact .zero _ _
  exact .inr (by rw [ho.div hz hy]; exact sub_lt_sub_right (hh.resolve_left hz) _)

theorem shift (ho : IsOrder o) (hy : y ≠ 0) (h : Higher o (z*y) r) :
    Higher o z (r-o y) := by
  simpa only [mul_div_cancel_right₀ _ hy] using divide ho hy h

/-- A contradiction at the larger of the two pole orders. -/
structure Scale (o : K → ℚ) (x p : K) (a : ℚ) : Prop where
  pos : 0 < a
  tilt : OrdGe o x (-a)
  speed : OrdGe o p (-a)
  attained : ¬(Higher o x (-a) ∧ Higher o p (-a))

theorem scale {x p : K} (h : ¬(OrdGe o x 0 ∧ OrdGe o p 0)) :
    ∃ a, Scale o x p a := by
  by_cases hx : OrdGe o x 0
  · have hp := not_and.mp h hx
    have hn := mt Or.inl hp
    have ht := lt_of_not_ge (mt Or.inr hp)
    exact ⟨-o p,neg_pos.mpr ht,by rw [neg_neg]; exact hx.mono ht.le,
      by rw [neg_neg]; exact .of_eq rfl,by rw [neg_neg]; exact fun e => (lt_irrefl _) (e.2.resolve_left hn)⟩
  have hn := mt Or.inl hx
  have ht := lt_of_not_ge (mt Or.inr hx)
  by_cases hp : OrdGe o p (o x)
  · exact ⟨-o x,neg_pos.mpr ht,by rw [neg_neg]; exact .of_eq rfl,by rwa [neg_neg],
      by rw [neg_neg]; exact fun e => (lt_irrefl _) (e.1.resolve_left hn)⟩
  have hpn := mt Or.inl hp
  have hpt := lt_of_not_ge (mt Or.inr hp)
  exact ⟨-o p,neg_pos.mpr (hpt.trans ht),by rw [neg_neg]; exact .inr hpt.le,
    by rw [neg_neg]; exact .of_eq rfl,by rw [neg_neg]; exact fun e => (lt_irrefl _) (e.2.resolve_left hpn)⟩

/-- If the mixed product is negligible, two squares cannot cancel. -/
theorem Scale.squares {x p A B : K} {a : ℚ} (h : Scale o x p a) (ho : IsOrder o)
    (hA : A ≠ 0) (hA' : o A = 0) (hB : B ≠ 0) (hB' : o B = 0)
    (hm : Higher o (x*p) (-(2*a))) (hh : Higher o (A*x^2 + B*p^2) (-(2*a))) :
    False := by
  have aux {f c : K} (hf : Higher o f (-a)) (hc : o c = 0) :
      Higher o (c*f^2) (-(2*a)) := by
    rw [mul_comm]
    exact ((hf.pow ho (by decide : 0 < 2)).mul_ge ho (.of_eq hc)).mono (by norm_num)
  have hs {f : K} (hf : Higher o (f^2) (-(2*a))) : Higher o f (-a) := by
    apply Higher.root ho (by decide : 0 < 2)
    exact hf.mono (by norm_num)
  apply h.attained
  by_cases hx : Higher o x (-a)
  · have hp := hh.sub ho (aux hx hA')
    rw [add_sub_cancel_left] at hp
    exact ⟨hx,hs (Higher.cancel ho hB hB' hp)⟩
  have hp : Higher o p (-a) := by
    by_contra hf
    have x0 := mt Or.inl hx
    have p0 := mt Or.inl hf
    have e := hm.resolve_left (mul_ne_zero x0 p0)
    rw [ho.mul _ _ x0 p0] at e
    linarith [le_of_not_gt (mt Or.inr hx),le_of_not_gt (mt Or.inr hf)]
  have hh' := hh.sub ho (aux hp hB')
  rw [add_sub_cancel_right] at hh'
  exact ⟨hs (Higher.cancel ho hA hA' hh'),hp⟩

end QS.ClockExclusion
