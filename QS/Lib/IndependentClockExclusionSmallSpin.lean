module

public import QS.Lib.IndependentClockExclusionAmplitude
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Intermediate spin at either of the two unmixed linear roots is
excluded by the C comparison at 4+b, 0<b<1. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField

noncomputable section

def slope (i : Bool) : ℚ := if i then 5/583 else -1/9

theorem root_eq (i : Bool) : root i = slope i := by
  cases i <;> norm_num [root,slope]

def entry (g b : ℚ) := -g*(2*b^3+21*b^2+42*b-49)-b^2+2*b+28

theorem entry_pos (i : Bool) {b : ℚ} (hl : 0 < b) (hu : b < 1) :
    0 < entry (4*slope i) b := by
  have ht : b^2 < b := by nlinarith
  have hh : b^3 < b^2 := by nlinarith [mul_lt_mul_of_pos_right hu (sq_pos_of_pos hl)]
  cases i <;> norm_num [slope,entry] <;> nlinarith [pow_pos hl 3]

variable {u : Site}

theorem small_G (hs : Higher u.o u.Y (-1)) : Higher u.o (u.G 1 - 4*u.square) 0 := by
  have ht := (divide u.ho u.kn hs).mono (show 0 ≤ -1-u.o u.k by rw [u.ok]; norm_num)
  unfold G
  rw [ite_eq_left rfl,add_sub_cancel_left]
  exact (ht.pow u.ho (by decide : 0 < 2)).mono (by norm_num)

theorem small_root (hs : Higher u.o u.Y (-1)) {i : Bool} (he : u.rootAt (root i)) :
    Higher u.o (u.G 1 - c (4*root i)) 0 := by
  unfold rootAt at he
  have ht := he.mul_ge u.ho (u.bounded (ofNat_mem _ 4))
  rw [map_mul,map_ofNat]
  convert (small_G hs).add u.ho (ht.mono (by norm_num)) using 1
  ring

theorem Growing.no_middle (h : u.Growing 1) (hs : Higher u.o u.Y (-1))
    {i : Bool} (he : u.rootAt (root i)) : OrdGe u.o u.Y 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  by_contra hy
  have hn := mt Or.inl hy
  let v := -u.o u.Y
  have hl : 0 < v := neg_pos.mpr (lt_of_not_ge (mt Or.inr hy))
  have hu : v < 1 := by unfold v; linarith [hs.resolve_left hn]
  have hv : u.o u.Y = -v := (neg_neg _).symm
  have hc := Edge.hot_between h hl hu hv
  have hd := h.d_eq le_rfl (small_root hs he)
  rw [show (4+v:ℚ) = 2+2*1+v by ring] at hc
  have hh := dropY h.speed hn hv hc
  unfold rootAt at he
  have ht := he.mul_ge u.ho (u.bounded (u.rational (4*(2*v^3+21*v^2+42*v+11))))
  have hx : Higher u.o ((entry (4*slope i) v:ℚ):Ser) 0 := by
    convert hh.add u.ho (ht.mono (by norm_num)) using 1
    unfold entry square
    rw [hd,dValue,root_eq]
    simp only [map_div₀,map_mul,map_add,map_ratCast,map_ofNat]
    push_cast
    field_simp [u.kn]
    ring
  exact (entry_pos i hl hu).ne' (by exact_mod_cast u.trivial (u.rational _) hx)

end
end QS.ClockExclusion.Site
