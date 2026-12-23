module

public import QS.Data.TransverseEndMixFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! There is no mixed indicial root for rational losses at most 13/4. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J : F}
variable {l : ℚ} {Y U V W : E} {d : Mix}

structure Mix.Laws (d : Mix) (z : Jet F) : Prop where
  sq : d.S^2 = -119795/3711
  e : z.c.e = -169/4
  Q : MixJet.shapeQ z d = .pure 0
  C : MixJet.shapeC z d = .pure 0

theorem mixedPositive (j : ℚ) (p : 0 < j) (k : j ≤ 13/4) :
    -3*j*(j+2)*(j+3)*(143492*j^3-2805516*j^2+16999595*j-32205205)/2474 ≠ 0 := by
  let t := 13/4-j
  have a : 0 ≤ t := sub_nonneg.mpr k
  have b : 143492*j^3-2805516*j^2+16999595*j-32205205 =
      -(143492*t^3+1406469*t^2+13242575*t/4+26623563/16) := by dsimp [t];ring
  rw [b]
  exact div_ne_zero (mul_ne_zero (by repeat' first | apply mul_ne_zero | linarith)
    (neg_ne_zero.mpr (by positivity))) (by norm_num)

set_option maxHeartbeats 2300000 in -- remove the mixed spin square and take the 2 by 2 determinant
theorem MixJet.vanish (f : MixJet z s J Y d l U V W) (h : Correct z)
    (r : d.Laws z) (p : l ≤ 13/4) : U = 0 ∧ V = 0 ∧ W = 0 := by
  have k := f.curvature
  have q := f.seriesQ.coeff (vanish_layerQ h.Q) r.Q
  have c := f.seriesC.coeff (vanish_layerC h.C) r.C
  let S := f.win.cc.res d.S
  have e : S^2 = -119795/3711 := by
    dsimp [S]
    rw [← map_pow,r.sq,map_div₀,map_neg,map_ofNat,map_ofNat]
  have ec : (z.c.e:ℂ) = -169/4 := by rw [r.e]; norm_num
  simp only [ec,map_div₀,map_ofNat,map_neg] at q c
  let j := (l:E)
  let A := 3711/7238*j^3 + 10765/14476*j^2 + 508439/28952*j + 145/4
  let B := 8*S*j^2 - 4*S*j - 40*S
  let C := -11133/14476*S*j^4 + 478719/28952*S*j^3 - 13341/3619*S*j^2 +
    716931/7238*S*j + 1653/2*S
  let D := 48*j^3 - 4519208/1237*j^2 - 1640700/1237*j + 36417680/1237
  have k' : V-3711/115808*j*U=0 := by linear_combination -3711*k/115808
  have a : A*U+B*W = 0 := by
    dsimp only [A,B]
    linear_combination q + 20*V*e - (16*j^2+86120/3711*j+2033756/3711)*k'
  have b : C*U+D*W = 0 := by
    dsimp only [C,D]
    linear_combination c - (-240*S*V+96*j^2*W+108*j*W-1368*W)*e -
      (-24*S*j^3+516*S*j^2-142304/1237*S*j+3823632/1237*S)*k'
  have nz : A*D-B*C ≠ 0 := by
    have eq : A*D-B*C =
        -3*j*(j+2)*(j+3)*(143492*j^3-2805516*j^2+16999595*j-32205205)/2474 := by
      dsimp only [A,B,C,D]
      linear_combination (22266/3619*j^6 - 44532/329*j^5 + 469515/7238*j^4 -
        527493/3619*j^3 - 23028606/3619*j^2 + 26303034/3619*j + 33060)*e
    rw [eq]
    dsimp only [j]
    exact_mod_cast mixedPositive l f.win.pos p
  have u := (mul_eq_zero.mp (show (A*D-B*C)*U=0 by linear_combination D*a-B*b)).resolve_left nz
  have w := (mul_eq_zero.mp (show (A*D-B*C)*W=0 by linear_combination A*b-C*a)).resolve_left nz
  exact ⟨u,by rw [u,mul_zero,sub_zero] at k';exact k',w⟩

end

end QS.RankTransverse.V
