module

public import QS.Lib.IndependentClockExclusionCold
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! At bounded tilt and linear speed the spin cannot have any pole.
The intermediate C face leaves -4b(b+2)(b+3) after using Q. -/

public section

namespace QS.ClockExclusion

open ActiveClock MomentField PressurePlace PressurePlace.Face

namespace Edge

theorem middle {u : Site} {b : ℚ} (h : u.Ordinary 1) (hx : OrdGe u.o u.x 0)
    (hb : 0 < b) (hb' : b < 1) (hy : u.o u.Y = -b) :
    Higher u.o (6*u.P^2*u.Y*(u.P^2*(64 - 20*(b:Ser)-24*(b:Ser)^2-4*(b:Ser)^3)
      + u.k^2*(16+(b:Ser)-(b:Ser)^2))) (-(4+b)) := by
  have he : Between floor point (1-b) b 1 b :=
    ⟨by linarith,hb,by simp [floor,point],by simp [floor,point],by simp [floor,point]⟩
  have ha : unit.val (environment u 1 b) = ((1:ℚ):Ser) := by simp [unit,Formula.val]
  have hc := he.row h (cold h hx) (.of_eq hy) ha (B := beta) rfl middle_c u.data.four_rows.1.c
  simp only [middleC,prod,sum,p2,k2,power,beta,Formula.val] at hc
  simp only [show environment u 1 b 0 = u.k from rfl,show environment u 1 b 5 = u.P from rfl,
    show environment u 1 b 6 = (b:Ser) from rfl,show environment u 1 b 12 = u.Y from rfl] at hc
  convert hc using 1 <;> push_cast <;> ring

end Edge

namespace Site

theorem Ordinary.cold_spin {u : Site} (h : u.Ordinary 1) (hx : OrdGe u.o u.x 0) :
    OrdGe u.o u.Y 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨hs,hr⟩ := h.fast_slope hx
  by_contra hy
  have hn := mt Or.inl hy
  let v := -u.o u.Y
  have hp : 0 < v := neg_pos.mpr (lt_of_not_ge (mt Or.inr hy))
  have hl : v < 1 := by unfold v; linarith [hs.resolve_left hn]
  have he : u.o u.Y = -v := (neg_neg _).symm
  have hc := Edge.middle h hx hp hl he
  let f := u.P^2*(64-20*(v:Ser)-24*(v:Ser)^2-4*(v:Ser)^3)+u.k^2*(16+(v:Ser)-(v:Ser)^2)
  have hf : Higher u.o f (-2) := by
    have hu : Higher u.o (f*u.P^2) (-(2+2*1)) := by
      have hr : Higher u.o ((f*u.P^2)*u.Y) (-(4+v)) := by
        apply kill (ofNat_mem u.F 6) (by norm_num)
        convert hc using 1
        unfold f
        ring
      exact (shift u.ho hn hr).mono (by rw [he]; linarith)
    exact dropSpeed h hu
  have hh : Higher u.o (4*u.P^2+u.k^2) (-2) := by
    unfold rootAt square at hr
    rw [map_div₀,map_neg,map_one,map_ofNat] at hr
    have hg := (hr.mul_ge u.ho (u.ho.ge_pow (.of_eq u.ok) 2)).mul_ge u.ho
      (u.bounded (ofNat_mem _ 4))
    convert hg.mono (show -2 ≤ 0 + (↑(2:ℕ):ℚ)* -1 + 0 by norm_num) using 1
    field_simp [u.kn]
    ring
  have ht : Higher u.o (u.P^2) (-2) := by
    have hd := hh.mul_ge u.ho (u.bounded (u.rational (16+v-v^2)))
    apply cancelRat (v := -4*v*(v+2)*(v+3))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp.ne') (by linarith)) (by linarith))
    convert hf.sub u.ho (hd.mono (by norm_num)) using 1
    unfold f
    push_cast
    ring
  have he' := ht.resolve_left (pow_ne_zero _ h.ne)
  rw [u.ho.pow h.ne,h.order] at he'
  norm_num at he'

end Site
end QS.ClockExclusion
