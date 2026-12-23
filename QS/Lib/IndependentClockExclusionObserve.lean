module

public import QS.Lib.IndependentClockExclusionSpecial
public import QS.Lib.IndependentClockExclusionFibreEquations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! At the clock place the logarithmic derivative of any nonzero
coefficient specializes to its rational order. Derivatives of
bounded coefficients specialize to zero. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre

open ActiveClock MomentField

noncomputable section

variable {u : Site}

structure Watch (f : Fibre u) where
  o : u.Res → ℚ
  law : ClockOrder (fun z => f.D z) f.t o

namespace Watch

variable {f : Fibre u} (p : Watch f)

theorem ho : IsOrder p.o := p.law.order
abbrev L := Out p.ho

theorem base (z : ℂ) : OrdGe p.o (u.constant z) 0 :=
  or_iff_not_imp_left.mpr fun h => (p.law.base _ (f.c_D z) h).ge

def ι : ℂ →+* p.L := center p.ho u.constant p.base

theorem char : CharZero p.L := charZero_of_injective_ringHom p.ι.injective

theorem val (z : ℂ) : Special p.ho (u.constant z) (p.ι z) := center_val _ _ _ z

theorem rat (s : ℚ) : Special p.ho (s:u.Res) (s:p.L) := by
  let := u.residue_char
  let := p.char
  simpa only [map_ratCast] using p.val (s:ℂ)

theorem tilt : Special p.ho f.x 1 := Special.of_one _ (f.tilt_limit p.law)

theorem log {z : u.Res} (hn : z ≠ 0) :
    Special p.ho (f.D z/z) (p.o z:p.L) := by
  apply (p.rat (p.o z)).shift
  have h := (p.law.action _ hn).mul_ge p.ho
    (OrdGe.of_eq (p.ho.inv hn) : OrdGe p.o z⁻¹ _)
  rw [add_neg_cancel] at h
  convert h using 1
  field_simp

theorem log_bounded (z : u.Res) : OrdGe p.o (f.D z/z) 0 := by
  by_cases hn : z = 0
  · rw [hn,div_zero];exact .zero _
  exact (p.log hn).bound

theorem deriv {z : u.Res} (hz : OrdGe p.o z 0) : Special p.ho (f.D z) 0 := by
  by_cases hn : z = 0
  · rw [hn,map_zero];exact Special.zero _
  apply Special.of_small
  rcases (hz.resolve_left hn).eq_or_lt with he|he
  · have hh := p.law.action z hn
    rw [← he,Rat.cast_zero,zero_mul,sub_zero] at hh
    exact hh
  have hh := (Higher.of_ge (OrdGe.of_eq (a := z) rfl) he).mul_ge p.ho (p.log_bounded z)
  rw [zero_add,mul_div_cancel₀ _ hn] at hh
  exact hh

theorem inverse {z : u.Res} (hz : ¬OrdGe p.o z 0) : Special p.ho z⁻¹ 0 := by
  obtain ⟨hn,hp⟩ := not_or.mp hz
  exact Special.of_small p.ho (.inr (by rw [p.ho.inv hn];exact neg_pos.mpr (lt_of_not_ge hp)))

theorem scaled_h (hv : ¬OrdGe p.o f.v 0) : Special p.ho (f.h/f.v) 1 := by
  have hn := (not_or.mp hv).1
  obtain ⟨w,hw⟩ := Special.of_bound p.ho (p.ho.ge_sub (p.log_bounded f.y) p.tilt.bound)
  have hh := hw.mul (p.inverse hv)
  rw [mul_zero] at hh
  rw [h,ell,add_div,div_self hn,div_eq_mul_inv]
  simpa only [add_zero] using (Special.one p.ho).add hh

theorem scaled_dh (hv : ¬OrdGe p.o f.v 0) : Special p.ho (f.D f.h/f.v) (p.o f.v:p.L) := by
  have hh := p.deriv (p.ho.ge_sub (p.log_bounded f.y) p.tilt.bound)
  have ha := hh.mul (p.inverse hv)
  rw [zero_mul] at ha
  rw [h,ell,map_add,add_div,div_eq_mul_inv (f.D (f.D f.y / f.y - f.x))]
  simpa only [add_zero] using (p.log (not_or.mp hv).1).add ha

end Watch
end
end QS.ClockExclusion.Site.Fibre
