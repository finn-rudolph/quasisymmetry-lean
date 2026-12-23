module

public import QS.Lib.IndependentClockExclusionHigh
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.IntermediateField

/-! The ordinary pole must be a pole of the speed. If the tilt also
has a pole, its principal term is forced by Riccati. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField LaurentSeries

variable (u : Site) {a : ℚ}

theorem initialW (ha : 0 < a) (hy : OrdGe u.o u.Y (-(max 1 a))) :
    Higher u.o (2*u.W) (-a) := by
  by_cases hn : u.Y = 0
  · exact .inl (by simp [W,hn])
  right
  rw [u.ho.mul _ _ two_ne (u.w_ne hn),u.two_ord,u.w_ord hn]
  have hh := hy.resolve_left hn
  rcases le_total a 1 with h | h
  · rw [max_eq_left h] at hh
    linarith
  rw [max_eq_right h] at hh
  linarith

theorem dominant (hs : Scale u.o u.x u.P a) (hv : Higher u.o u.v (-a))
    (hy : OrdGe u.o u.Y (-(max 1 a))) : u.P ≠ 0 ∧ u.o u.P = -a := by
  by_cases hp : Higher u.o u.P (-a)
  · have hx := u.initial_x hs.pos hs.tilt hs.speed hv
    have hh := (hp.mul_ge u.ho hs.tilt).mul_ge u.ho (u.bounded (u.rational a))
    rw [show u.P * u.x * (a:Ser) = (a:Ser)*u.P*u.x by ring] at hh
    have hh' := hx.add u.ho (hh.mono (by linarith))
    rw [sub_add_cancel] at hh'
    have hh'' := hh'.sub u.ho ((u.initialW hs.pos hy).mono (by linarith [hs.pos]))
    rw [add_sub_cancel_right] at hh''
    exact (hs.attained ⟨Higher.root u.ho (by decide : 0 < 2)
      (hh''.mono (by norm_num)),hp⟩).elim
  have hn := mt Or.inl hp
  exact ⟨hn,le_antisymm (le_of_not_gt (mt Or.inr hp)) (hs.speed.resolve_left hn)⟩

structure Ordinary (a : ℚ) : Prop where
  positive : 0 < a
  ne : u.P ≠ 0
  order : u.o u.P = -a
  drift : Higher u.o u.v (-a)
  spin : OrdGe u.o u.Y (-(max 1 a))
  tilt : OrdGe u.o u.x 0 ∨
    (u.x ≠ 0 ∧ u.o u.x = -a ∧ Higher u.o (u.x - (a:Ser)*u.P) (-a))

theorem ordinary (hs : Scale u.o u.x u.P a) (hv : Higher u.o u.v (-a)) : u.Ordinary a := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hy := u.high_bound hs hv
  obtain ⟨hn,hp⟩ := u.dominant hs hv hy
  refine ⟨hs.pos,hn,hp,hv,hy,?_⟩
  by_cases hx : OrdGe u.o u.x 0
  · exact .inl hx
  right
  have hx₀ := mt Or.inl hx
  have hx' := lt_of_not_ge (mt Or.inr hx)
  have ha := neg_lt_zero.mpr hs.pos
  have hh := u.principal u.xm (OrdGe.of_eq rfl) ha hv hs.speed
  rw [u.dtilt,show u.x^2 + u.lower + 2*u.W + (u.o u.x:Ser)*u.P*u.x =
       (u.x+(u.o u.x:Ser)*u.P)*u.x+(u.lower+2*u.W) by ring] at hh
  have hw := (Higher.of_ge u.lower_bound ha).add u.ho (u.initialW hs.pos hy)
  have hz := hh.sub u.ho (hw.mono (by linarith))
  rw [add_sub_cancel_right] at hz
  have hr := (shift u.ho hx₀ hz).mono (show -a ≤ u.o u.x + -a - u.o u.x by linarith)
  have he : u.o u.x = -a := by
    refine (hs.tilt.resolve_left hx₀).eq_or_lt.elim Eq.symm fun h' => False.elim ?_
    have hh' := hr.sub u.ho (.inr h')
    rw [add_sub_cancel_left] at hh'
    have hm : (u.o u.x:Ser) ≠ 0 := by exact_mod_cast hx'.ne
    have hv' := Higher.cancel u.ho hm (u.unit (u.rational _) hm) hh'
    exact hp.not_gt (hv'.resolve_left hn)
  rw [he,Rat.cast_neg] at hr
  refine ⟨hx₀,he,?_⟩
  convert hr using 1
  ring

end QS.ClockExclusion.Site
