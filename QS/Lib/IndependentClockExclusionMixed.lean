module

public import QS.Lib.IndependentClockExclusionSmallSpin
public import QS.Lib.IndependentClockExclusionSteep
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! Extract either sign of the leading spin at the mixed root.
This uses no residue field closure, only square roots of scalars. -/

public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField

variable {u : Site}

theorem extract_square {z : Ser} {v : ℂ} (h : Higher u.o (z^2-c v) 0) :
    ∃ S : ℂ, S^2 = v ∧ Higher u.o (z-c S) 0 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq v (by decide : 0 < 2)
  rw [← ht,map_pow,sq_sub_sq,mul_comm,show (0:ℚ) = 0+0 by norm_num] at h
  rcases alternative h with h | h
  · exact ⟨_,ht,h⟩
  exact ⟨-t,by rw [neg_sq,ht],by rwa [map_neg,sub_neg_eq_add]⟩

theorem Growing.amplitude (h : u.Growing 1) (hy : ¬ Higher u.o u.Y (-1))
    (he : u.rootAt mixed) :
    ∃ S : ℂ, S^2 = 29/(16*mixed)-4 ∧ Higher u.o (u.Y/u.P - c S) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  apply extract_square
  have hg := h.g_large le_rfl hy
  have hh : largeG 1 = 29/16 := by norm_num [largeG]
  rw [hh] at hg
  unfold rootAt at he
  have ht := he.mul_ge u.ho (u.bounded (C_mem _ (29/(16*mixed))))
  have hv := hg.sub u.ho (ht.mono (by norm_num))
  have hn : u.square ≠ 0 := pow_ne_zero _ (div_ne_zero h.speed.ne u.kn)
  have ho : u.o u.square = 0 := by
    rw [square,u.ho.pow (div_ne_zero h.speed.ne u.kn),u.ho.div h.speed.ne u.kn,h.speed.order,u.ok]
    norm_num
  convert (divide u.ho hn hv).mono (show 0 ≤ 0-u.o u.square by rw [ho]; norm_num) using 1
  simp only [G,ite_true,square,T,mixed,c,map_sub,map_neg,map_mul,map_div₀,map_ofNat]
  push_cast
  field_simp [u.kn,h.speed.ne]
  ring

theorem Growing.line_of_small (h : u.Growing 1) (hy : Higher u.o u.Y (-1))
    {i : Bool} (hr : u.rootAt (root i)) : u.Line (.bounded i) :=
  ⟨h,hr,fun _ _ => h.no_middle hy hr,by simp⟩

theorem Growing.line_of_large (h : u.Growing 1) (hy : ¬ Higher u.o u.Y (-1))
    (hr : u.rootAt mixed) : u.Line .large :=
  ⟨h,hr,by simp,fun _ => h.amplitude hy hr⟩

end QS.ClockExclusion.Site
