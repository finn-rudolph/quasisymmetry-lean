module

public import QS.Lib.IndependentClockExclusionVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer supports of scalar polynomials through order two. -/

public section

namespace QS.ClockExclusion.Parameter

open ActiveClock MomentField

variable {u : Site} {t : Parameter u} {s : ℚ} {x : Ser}

theorem bound_sq (t : Parameter u) (d : ℂ) : OrdGe u.o (c d*t.z^2) 2 :=
  (u.ho.ge_mul (u.bounded (C_mem _ d)) (u.ho.ge_pow t.ge_z 2)).mono (by norm_num)

theorem Reg.strip (h : t.Reg s x) (hx : Higher u.o x 0) (hs : 0 ≤ s) :
    ∃ b d, Higher u.o (x-(c b*t.z+c d*t.z^2)) s := by
  obtain ⟨a,b,d,h⟩ := h
  have hh := hx.sub u.ho (h.mono hs)
  rw [sub_sub_cancel,approx] at hh
  have hb := Higher.of_ge (u.ho.ge_mul (u.bounded (C_mem _ b)) t.ge_z)
    (show (0:ℚ) < 0+1 by norm_num)
  have he := (hh.sub u.ho (Higher.of_ge (t.bound_sq d) (by norm_num))).sub u.ho hb
  rw [add_sub_cancel_right,add_sub_cancel_right] at he
  rw [approx,u.trivial (C_mem _ _) he,zero_add] at h
  exact ⟨b,d,h⟩

theorem Reg.strip₂ (h : t.Reg s x) (hx : Higher u.o x 1) (hs : 1 ≤ s) :
    ∃ d, Higher u.o (x-c d*t.z^2) s := by
  obtain ⟨b,d,h⟩ := h.strip (hx.mono zero_le_one) (zero_le_one.trans hs)
  have hh := (hx.sub u.ho (h.mono hs)).sub u.ho (Higher.of_ge (t.bound_sq d) (by norm_num))
  rw [sub_sub_cancel,add_sub_cancel_right] at hh
  have hb := (shift u.ho t.nz hh).mono (show 0 ≤ 1-u.o t.z by rw [t.order]; norm_num)
  rw [u.trivial (C_mem _ _) hb,zero_mul,zero_add] at h
  exact ⟨d,h⟩

theorem Reg.first (h : t.Reg s x) (hx : Higher u.o x 0) (hs : 0 ≤ s) (hl : s < 1) :
    Higher u.o x s := by
  obtain ⟨b,d,h⟩ := h.strip hx hs
  have hh := u.ho.ge_add ((u.ho.ge_mul (u.bounded (C_mem _ b)) t.ge_z).mono
    (show (1:ℚ) ≤ 0+1 by norm_num)) ((t.bound_sq d).mono (by norm_num))
  simpa only [sub_add_cancel] using h.add u.ho (Higher.of_ge hh hl)

theorem Reg.second (h : t.Reg s x) (hx : Higher u.o x 1) (hs : 1 ≤ s) (hl : s < 2) :
    Higher u.o x s := by
  obtain ⟨d,h⟩ := h.strip₂ hx hs
  simpa only [sub_add_cancel] using h.add u.ho (Higher.of_ge (t.bound_sq d) hl)

theorem Reg.coeff₂ (h : t.Reg 2 (x*t.z^2)) (hx : OrdGe u.o x 0) :
    ∃ d, Higher u.o (x-c d) 0 := by
  have hh : Higher u.o (x*t.z^2) 1 :=
    Higher.of_ge (u.ho.ge_mul hx (u.ho.ge_pow t.ge_z 2)) (by norm_num)
  obtain ⟨d,hd⟩ := h.strip₂ hh (by norm_num)
  rw [← sub_mul] at hd
  exact ⟨d,(shift u.ho (pow_ne_zero 2 t.nz) hd).mono (by
    rw [u.ho.pow t.nz,t.order]; norm_num)⟩

end QS.ClockExclusion.Parameter
