module

public import QS.Data.TransverseEndSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.IsSquare
/-! The indicial determinants for the two pure profiles have no positive rational roots below five. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

private theorem irr (a b c r : ℚ) (h : ¬ IsSquare (b^2-4*a*c)) :
    a*r^2-b*r+c ≠ 0 := by
  intro e
  apply h
  exact ⟨2*a*r-b,by linear_combination -4*a*e⟩

theorem noResonance (j : ℚ) (p : 0 < j) (l : j < 5) :
    (j+2)*(8*j^2-11*j-40) ≠ 0 ∧ (j-5)*(8*j^2-59*j+65) ≠ 0 ∧
    (j+2)*(40*j^2-683*j-200) ≠ 0 ∧ (j+3)*(40*j^2-1243*j+5529) ≠ 0 := by
  simp only [sub_eq_add_neg]
  refine ⟨mul_ne_zero (by linarith) ?_,mul_ne_zero (by linarith) ?_,
    mul_ne_zero (by linarith) ?_,mul_ne_zero (by linarith) ?_⟩
  · simpa only [sub_eq_add_neg] using irr 8 11 (-40) j (by norm_num)
  · simpa only [sub_eq_add_neg] using irr 8 59 65 j (by norm_num)
  · simpa only [sub_eq_add_neg] using irr 40 683 (-200) j (by norm_num)
  · simpa only [sub_eq_add_neg] using irr 40 1243 5529 j (by norm_num)

variable {z : Jet F} {s : Scale o z.K E} {J : F}
variable {j : ℚ} {Y U V W : E} {d : Trial}

structure Trial.Laws (d : Trial) (z : Jet F) : Prop where
  inv : d.B*d.y=1
  e : z.c.e = -6-80*d.y
  branch : d.y = -1/9 ∨ d.y = 5/583
  Q : TestJet.shapeQ z d = .pure 0
  C : TestJet.shapeC z d = .pure 0

set_option maxHeartbeats 1200000 in -- two factorizations in the residue field
theorem TestJet.vanish (f : TestJet z s J Y d j U V W) (h : Correct z)
    (k : d.Laws z) : U = 0 ∧ V = 0 ∧ W = 0 := by
  have r := f.curvature
  have q := f.seriesQ.coeff (vanish_layerQ h.Q) k.Q
  have c := f.seriesC.coeff (vanish_layerC h.C) k.C
  obtain ⟨q₁,c₁,q₂,c₂⟩ := noResonance j f.win.pos f.win.lim
  have i : V=0 ∧ W=0 := by
    rcases k.branch with y|y
    · have b : d.B = -9 := by have v := f.inv; rw [y] at v;linarith
      rw [b,map_neg,map_ofNat] at r
      rw [b,k.e,y] at q c
      simp only [map_div₀,map_sub,map_mul,map_neg,map_one,map_ofNat] at q c
      refine ⟨(mul_eq_zero.mp (show ((j:E)+2)*(8*(j:E)^2-11*(j:E)-40)*V = 0 by
        linear_combination ((j:E)*q+80*r/9)/2)).resolve_left (by exact_mod_cast q₁),?_⟩
      exact (mul_eq_zero.mp (show ((j:E)-5)*(8*(j:E)^2-59*(j:E)+65)*W = 0 by
        linear_combination c/6)).resolve_left (by exact_mod_cast c₁)
    have b : d.B = 583/5 := by have v := f.inv; rw [y] at v;linarith
    rw [b,map_div₀,map_ofNat,map_ofNat] at r
    rw [b,k.e,y] at q c
    simp only [map_div₀,map_sub,map_mul,map_neg,map_one,map_ofNat] at q c
    refine ⟨(mul_eq_zero.mp (show ((j:E)+2)*(40*(j:E)^2-683*(j:E)-200)*V = 0 by
      linear_combination 5*((j:E)*q-400*r/583)/2)).resolve_left (by exact_mod_cast q₂),?_⟩
    exact (mul_eq_zero.mp (show ((j:E)+3)*(40*(j:E)^2-1243*(j:E)+5529)*W = 0 by
      linear_combination 5*c/6)).resolve_left (by exact_mod_cast c₂)
  rw [i.1,mul_zero,add_zero] at r
  exact ⟨(mul_eq_zero.mp r).resolve_left (Rat.cast_ne_zero.mpr f.win.pos.ne'),i⟩

end

end QS.RankTransverse.V
