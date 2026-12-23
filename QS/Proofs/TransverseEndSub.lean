module

public import QS.Data.TransverseEndTilt
public import QS.Proofs.TransverseEndTiltData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Eliminate the spin amplitude and H₂₂ in the open interval between bounded and linear tilt. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

theorem sub_R {B U D H : E}
    (q : 4*U*B+16*U+B*D+2*B+4 = 0)
    (m : 316*U^2*B^2+1144*U^2*B-192*U^2+64*U*B^2*D+4*U*B^2-24*U*B*D-
      48*U*B-204*U+12*B^2*H-3*B^2*D^2-B^2*D-8*B^2-6*B*D-16*B-12 = 0)
    (n : 24*U^2*B^3+1240*U^2*B^2+3592*U^2*B-132*U*B^3*D-812*U*B^3-
      380*U*B^2*D-1792*U*B^2-336*U*B*D-2016*U*B-1140*U+36*B^3*H-36*B^3*D^2+
      B^3*D+104*B^3-21*B^2*D^2-142*B^2*D+308*B^2-84*B*D+176*B+48 = 0) :
    -12*(5*B^3*U^2+52*B^3*U-B^3-36*B^2*U^2+186*B^2*U-6*B^2-
          70*B*U^2+221*B*U-9*B+95*U-4) = 0 := by
  linear_combination n-3*B*m-(-216*B^2*U+58*B^2+208*B*U+26*B+D*(-27*B^2-21*B))*q

set_option maxHeartbeats 800000 in -- eliminate U by the affine C equation
theorem sub_bad {U : E} (p : -(1/2:ℚ) < b) (nb : b ≠ 0)
    (r : -12*(5*(b:E)^3*U^2+52*(b:E)^3*U-(b:E)^3-36*(b:E)^2*U^2+186*(b:E)^2*U-6*(b:E)^2-
          70*(b:E)*U^2+221*(b:E)*U-9*(b:E)+95*U-4) = 0)
    (l : U = 0 ∨ 6*(b:E)^2*U-6*(b:E)^2+10*(b:E)*U-14*(b:E)-9 = 0) : False := by
  rcases l with e|e
  · rw [e] at r
    have v : 12*((b:E)+1)^2*((b:E)+4) = 0 := by linear_combination r
    have u : 12*(b+1)^2*(b+4) = 0 := by exact_mod_cast v
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by linarith))) (by linarith)) u
  have v : -36*(b:E)*(2*(b:E)+1)*(2*(b:E)+3)*
      (168*(b:E)^4+780*(b:E)^3+1367*(b:E)^2+1076*(b:E)+320) = 0 := by
    linear_combination (6*(b:E)^2+10*(b:E))^2*r -
      (-4104*(b:E)^5-17880*(b:E)^4-27684*(b:E)^3-17712*(b:E)^2-3840*(b:E)+
        U*(-360*(b:E)^5+1992*(b:E)^4+9360*(b:E)^3+8400*(b:E)^2))*e
  have u : -36*b*(2*b+1)*(2*b+3)*(168*b^4+780*b^3+1367*b^2+1076*b+320) = 0 := by
    exact_mod_cast v
  have g : 0 < b+1/2 := by linarith
  have z : 0 < 168*b^4+780*b^3+1367*b^2+1076*b+320 := by
    linarith only [pow_pos g 4,pow_pos g 3,pow_pos g 2,g]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nb)
    (by linarith)) (by linarith)) z.ne') u

theorem Growing.notSub (w : Growing z s J b Y) (h : Correct z) (l : b < 1) : False := by
  obtain ⟨T,t⟩ := w.of_first h l.le
  have d := w.pair t
  have p := w.pos
  have q := (mul_eq_zero.mp (edge_SubTiltQ p l h.Q d)).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ w.nz)) (Rat.cast_ne_zero.mpr p.ne'))
  have m := (mul_eq_zero.mp (edge_SubTiltM p l (w.crossProfile h l.le) h.M d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ w.nz))
  have n := (mul_eq_zero.mp (edge_SubTiltN p l h.N d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ w.nz))
  have r := sub_R (B := (b:E)) (U := T^2) (D := s.real z.c.e) (H := s.real (z.c.higher 2 2))
    q (by linear_combination m) (by linear_combination n)
  apply sub_bad (by linarith : -(1/2:ℚ) < b) p.ne' r
  by_cases nt : T = 0
  · exact Or.inl (by rw [nt];ring)
  have c := (mul_eq_zero.mp (edge_SubTiltC p l h.C d)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) nt) (pow_ne_zero _ w.nz))
  exact Or.inr (by linear_combination c - 3*(b:E)*q)

end

end QS.RankTransverse.V
