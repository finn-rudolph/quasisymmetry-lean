module

public import QS.Lib.IndependentClockExclusionBoundedValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! At bounded tilt the speed cannot have a sublinear pole. The
linear case has zero leading spin and speed square -1/4. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField LaurentSeries

noncomputable section

def square (u : Site) := (u.P/u.k)^2
def rootAt (u : Site) (v : ℂ) := Higher u.o (u.square-c v) 0

variable {u : Site} {a b : ℚ} {f g : Ser}

theorem kill (hb : f ∈ u.F) (hn : f ≠ 0) (he : Higher u.o (f*g) b) : Higher u.o g b :=
  Higher.cancel u.ho hn (u.unit hb hn) he

theorem cancelRat {v : ℚ} (hn : v ≠ 0) (he : Higher u.o ((v:Ser)*g) b) :
    Higher u.o g b := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  exact kill (u.rational v) (by exact_mod_cast hn) he

theorem ksq (u : Site) : ¬ Higher u.o (u.k^2) (-2) := by
  intro h
  have hh := h.resolve_left (pow_ne_zero _ u.kn)
  rw [u.ho.pow u.kn,u.ok] at hh
  norm_num at hh

theorem dropSpeed (h : u.Ordinary a) (e : Higher u.o (f*u.P^2) (-(b+2*a))) :
    Higher u.o f (-b) :=
  (shift u.ho (pow_ne_zero _ h.ne) e).mono (by rw [u.ho.pow h.ne,h.order]; push_cast; linarith)

theorem exactSpin (hy : OrdGe u.o u.Y (-a)) (he : ¬ Higher u.o u.Y (-a)) :
    u.Y ≠ 0 ∧ u.o u.Y = -a := by
  have hn := mt Or.inl he
  exact ⟨hn,le_antisymm (le_of_not_gt (mt Or.inr he)) (hy.resolve_left hn)⟩

theorem Ordinary.no_shallow (h : u.Ordinary a) (hx : OrdGe u.o u.x 0) (ha : a < 1) : False := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨hq,hc⟩ := Edge.shallow h hx ha
  have hq' : Higher u.o (4*u.Y^2+u.k^2) (-2) := by
    apply dropSpeed h
    apply cancelRat (v := 2*a) (by linarith [h.positive])
    convert hq using 1
    push_cast
    ring
  by_cases hy : Higher u.o u.Y (-1)
  · have ht := (hy.pow u.ho (by decide : 0 < 2)).mul_ge u.ho (u.bounded (ofNat_mem _ 4))
    apply u.ksq
    convert hq'.sub u.ho (ht.mono (by push_cast; linarith)) using 1
    ring
  have hs := h.spin
  rw [max_eq_left ha.le] at hs
  obtain ⟨hn,he⟩ := exactSpin hs hy
  have hc' : Higher u.o (16*(a:Ser)*u.Y^2+(7*(a:Ser)+9)*u.k^2) (-2) := by
    have hh := kill (u := u) (ofNat_mem u.F 6) (by norm_num)
      (g := (16*(a:Ser)*u.Y^2+(7*(a:Ser)+9)*u.k^2)*u.Y*u.P^2)
      (b := -(3+2*a)) (by convert hc using 1; ring)
    exact (shift u.ho hn (dropSpeed h hh)).mono (by rw [he]; norm_num)
  have hh := hq'.mul_ge u.ho (u.bounded (u.rational (4*a)))
  apply u.ksq
  apply cancelRat (v := 3*a+9) (by linarith [h.positive])
  convert hc'.sub u.ho (hh.mono (by norm_num)) using 1
  push_cast
  ring

theorem Ordinary.fast_slope (h : u.Ordinary 1) (hx : OrdGe u.o u.x 0) :
    Higher u.o u.Y (-1) ∧ u.rootAt (-1/4) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨hq,hc⟩ := Edge.fast h hx
  have hq' : Higher u.o (4*u.Y^2+4*u.P^2+u.k^2) (-2) := by
    apply dropSpeed h
    apply kill (ofNat_mem u.F 2) two_ne
    convert hq using 1 <;> ring
  have hs := h.spin
  rw [max_self] at hs
  have hy : Higher u.o u.Y (-1) := by
    by_contra he
    obtain ⟨hn,ho⟩ := exactSpin hs he
    have ht := kill (u := u) (ofNat_mem u.F 96) (by norm_num)
      (g := (u.Y^2+u.P^2+u.k^2)*u.Y*u.P^2) (b := -(3+2*1))
      (by convert hc using 1 <;> ring)
    have hh := (shift u.ho hn (dropSpeed h ht)).mul_ge u.ho (u.bounded (ofNat_mem _ 4))
    apply u.ksq
    apply kill (ofNat_mem u.F 3) (by norm_num)
    convert (hh.mono (show -2 ≤ -3-u.o u.Y+0 by rw [ho]; norm_num)).sub u.ho hq' using 1
    ring
  refine ⟨hy,?_⟩
  have ht := (hy.pow u.ho (by decide : 0 < 2)).mul_ge u.ho (u.bounded (ofNat_mem _ 4))
  have hh := hq'.sub u.ho (ht.mono (by push_cast; linarith))
  have hd := divide u.ho (pow_ne_zero 2 u.kn) hh
  unfold rootAt square
  apply kill (ofNat_mem u.F 4) (by norm_num)
  convert hd.mono (show 0 ≤ -2-u.o (u.k^2) by rw [u.ho.pow u.kn,u.ok]; norm_num) using 1
  rw [map_div₀,map_neg,map_one,map_ofNat]
  field_simp [u.kn]
  ring

end
end QS.ClockExclusion.Site
