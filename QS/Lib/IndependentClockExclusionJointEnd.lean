module

public import QS.Lib.IndependentClockExclusionJointNorm
public import QS.Lib.IndependentClockExclusionMixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! The sublinear contradiction and all three linear slopes. -/

public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField Edge

variable {u : Site} {a : ℚ}

theorem Growing.replace_G (h : u.Growing a) (ha : a ≤ 1)
    {y : Ser} (hy : Higher u.o (u.G a-y) 0) :
    Higher u.o (discrepancy (a:Ser) y (Edge.R u a)) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hl : u.Lead (u.G a) y 0 := ⟨by rw [neg_zero]; exact g_bound h ha,by rwa [neg_zero]⟩
  have hr : u.Lead (Edge.R u a) (Edge.R u a) 0 :=
    Lead.refl (by rw [neg_zero]; exact r_bound h)
  have h₁ := hl.scalar (u.rational (-624*a^3-2232*a^2-2652*a-1140))
  have h₂ := (hl.pow 2).scalar (u.rational (-60*a^3+432*a^2+840*a))
  have h₃ := (hl.mul hr).scalar (u.rational 67812)
  simp only [mul_zero,add_zero] at h₂ h₃
  have hh := ((h₁.add h₂).sub h₃).small
  rw [neg_zero] at hh
  convert (discrepancy_small h ha).sub u.ho hh using 1
  unfold discrepancy
  push_cast
  ring

theorem discrepancy_at (h : u.Growing a) (ha : a < 1) {b : ℚ}
    (hb : Higher u.o (u.G a-(b:Ser)) 0) : discrepancy a b 0 = 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hh := h.replace_G ha.le hb
  rw [Edge.R,ite_eq_right ha.ne] at hh
  have ht : Higher u.o ((discrepancy a b 0:ℚ):Ser) 0 := by
    unfold discrepancy at *
    push_cast
    exact hh
  exact_mod_cast u.trivial (u.rational _) ht

theorem shallow_low {a : ℚ} (ha : 0 < a) :
    discrepancy a 0 0 = 90*a^3*shallow₀ (1/a) := by
  unfold discrepancy shallow₀
  field_simp
  ring

theorem shallow_high {a : ℚ} (ha : 0 < a) :
    discrepancy a (largeG a) 0 = 90*a^3*shallow₁ (1/a) := by
  unfold discrepancy shallow₁ largeG
  field_simp
  ring

theorem shallow_NM (h : u.Growing a) (ha : a < 1) :
    shallow₀ (1/a) = 0 ∨ shallow₁ (1/a) = 0 := by
  have hp := h.speed.positive
  have hn : 90*a^3 ≠ 0 := by positivity
  by_cases hs : Higher u.o u.Y (-1)
  · have ht := (divide u.ho u.kn hs).mono (show 0 ≤ -1-u.o u.k by rw [u.ok]; norm_num)
    have hg : Higher u.o (u.G a-((0:ℚ):Ser)) 0 := by
      rw [G,ite_eq_right ha.ne,zero_add,Rat.cast_zero,sub_zero]
      exact (ht.pow u.ho (by decide : 0 < 2)).mono (by norm_num)
    exact .inl ((mul_eq_zero.mp ((shallow_low hp).symm.trans
      (discrepancy_at h ha hg))).resolve_left hn)
  exact .inr ((mul_eq_zero.mp ((shallow_high hp).symm.trans
    (discrepancy_at h ha (h.g_large ha.le hs)))).resolve_left hn)

theorem small_list (h : u.Growing 1) (hs : Higher u.o u.Y (-1)) :
    u.rootAt (root false) ∨ u.rootAt (root true) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hh := h.replace_G le_rfl (small_G hs)
  apply alternative (a := 0) (b := 0)
  rw [zero_add]
  apply cancelRat (v := -251856) (by norm_num)
  convert hh using 1
  simp only [root,discrepancy,Edge.R,ite_true,ite_false,Bool.false_eq_true,
    map_neg,map_div₀,map_ofNat,map_one,Rat.cast_one]
  push_cast
  ring

theorem large_list (h : u.Growing 1) (hs : ¬ Higher u.o u.Y (-1)) :
    u.rootAt mixed := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hh := h.replace_G le_rfl (h.g_large le_rfl hs)
  unfold rootAt
  apply cancelRat (v := -90*3*57904/128) (by norm_num)
  convert hh using 1
  simp only [mixed,discrepancy,Edge.R,ite_true,map_neg,map_div₀,map_ofNat,largeG]
  push_cast
  ring

theorem linear_list (h : u.Growing 1) : ∃ i, u.Line i := by
  by_cases hy : Higher u.o u.Y (-1)
  · rcases small_list h hy with he|he
    · exact ⟨_,h.line_of_small hy he⟩
    exact ⟨_,h.line_of_small hy he⟩
  exact ⟨_,h.line_of_large hy (large_list h hy)⟩

end QS.ClockExclusion.Site
