module

public import QS.Proofs.PlaceTiltLiftBothLast
public import QS.Proofs.PlaceTiltLiftBothOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! In the simultaneous case the calibrated M and N rows suffice.
After the second compatibility test, `BothHigh` verifies the proposed
Taylor series. The identities in `BothThird` and `BothLast` read M and N
on this series. The first remaining relation has the form W L(χ) = −c.
Clear W without division to get two incompatible quadratics in χ.

The scaled variable is 1/(A k). -/

public section

namespace QS.PressurePlace.LiftJet.Line.Both

open Formula Cert Face Rows Taylor
open scoped LaurentSeries WithZero ComplexConjugate

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ} {A S : ℂ}

theorem conflict (a : ℕ → ℂ) (h : relation.val a = 0)
    (h4 : eq₄.val a = 0) (h5 : eq₅.val a = 0) : False := by
  rw [relation,val,val,val] at h
  rw [eq₄,val,val] at h4
  rw [eq₅,val,val,val,val,val] at h5
  have f : (offset:ℂ)*p₄.val a - pivot.val a*q₄.val a = 0 := by
    linear_combination p₄.val a*h - pivot.val a*h4
  have g : (offset:ℂ)^2*p₅.val a - offset*pivot.val a*q₅.val a +
      pivot.val a^2*(c₅:ℂ) = 0 := by
    linear_combination pivot.val a^2*h5 +
      (((offset:ℂ) - W.val a*pivot.val a)*p₅.val a - pivot.val a*q₅.val a)*h
  clear h h4 h5
  simp only [p₄,p₅,q₄,q₅,pivot,offset,c₅,quadχ,linχ,val] at f g
  generalize χ.val a = z at f g
  push_cast at f g
  grind

theorem third_balance (g : Ratio A S) (l : Base h v x p Y e A (A*S))
    (hr : RealParams e) (c : Candidate e (here e A S) A S series)
    (j : Close v k x p Y (here e A S) series 3) :
    residual.val (here e A S) = 0 ∧ relation.val (here e A S) = 0 := by
  let a := here e A S
  have hm := checked g l third_m
  have hn := checked g l third_n
  have mm := j.vanish g l c m_bound l.m
  have nn := j.vanish g l c n_bound l.n
  unfold atC at mm nn
  have ha : alpha.val a ≠ 0 := l.na
  have hs : s.val a ≠ 0 := g.ns
  have hu : n.val a ≠ 0 := l.motion.nn
  rw [val_subF,mm,zero_sub,neg_eq_zero,m₃,val_sc,val,val,val] at hm
  have h0 := (mul_eq_zero.mp hm).resolve_left (by norm_num)
  have h1 := (mul_eq_zero.mp h0).resolve_left ha
  have h2 := (mul_eq_zero.mp h1).resolve_left hu
  have hf : residual.val a = 0 := (mul_eq_zero.mp h2).resolve_left hs
  rw [val_subF,val_sc,nn,mul_zero,zero_sub,neg_eq_zero,n₃,val_sc,val,val_power] at hn
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (by norm_num))).resolve_left
    (pow_ne_zero _ ha)
  rw [val,val,val,val_subF,val_sc,hf,mul_zero,zero_sub,val_sc,val_sc] at hh
  change S * _ + _ = 0 at hh
  unfold RealParams at hr
  have he := (g.separate (by
    simp [relation,pivot,linχ,χ,W,n,ni,val_power,val_sqF,val,here,hr,map_ofNat])
    (by simp [real₃,linχ,χ,W,n,ni,timesQ,frac,val_power,val_sqF,val_sc,val,here,hr,map_ofNat])
    hh).1
  refine ⟨hf,?_⟩
  have hab := (mul_eq_zero.mp he).resolve_left hu
  exact (mul_eq_zero.mp (neg_eq_zero.mp hab)).resolve_left (by norm_num)

theorem final_balance (g : Ratio A S) (l : Base h v x p Y e A (A*S))
    (c : Candidate e (here e A S) A S series) (hf : residual.val (here e A S) = 0)
    (j4 : Close v k x p Y (here e A S) series 4)
    (j5 : Close v k x p Y (here e A S) series 5) :
    eq₄.val (here e A S) = 0 ∧ eq₅.val (here e A S) = 0 := by
  let a := here e A S
  have h4 := checked g l fourth_m
  have h5 := checked g l fifth_m
  have m4 := j4.vanish g l c m_bound l.m
  have m5 := j5.vanish g l c m_bound l.m
  unfold atC at m4 m5
  rw [val_subF,val_sc,val,val,m4,mul_zero,mul_zero,mul_zero,zero_sub,neg_eq_zero,
    m₄,val_sc,val_subF,val_sc,val,hf,mul_zero,mul_zero,zero_sub,val_sc] at h4
  rw [val_subF,val_sc,val,val,val,m5,mul_zero,mul_zero,mul_zero,mul_zero,zero_sub,neg_eq_zero,
    m₅,val_sc,val,val_subF,val_sc,val_sc,val,hf,mul_zero,mul_zero,sub_zero] at h5
  have hs : s.val (here e A S) ≠ 0 := g.ns
  exact ⟨(mul_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left
    (by norm_num)))).resolve_left (by norm_num [b₄]),
    (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left
      (by norm_num))).resolve_left hs)).resolve_left (by norm_num [b₅])⟩

theorem impossible (g : Ratio A S) (hr : RealParams e)
    (l : Base h v x p Y e A (A*S)) : False := by
  obtain ⟨c,j₂⟩ := prepared g l hr more
  have j₃ := advance g l c (solves g l third_motion) j₂
  have j₄ := advance g l c (solves g l fourth_motion) j₃
  have j₅ := advance g l c (solves g l fifth_motion) j₄
  obtain ⟨hf,h⟩ := third_balance g l hr c j₃
  obtain ⟨h4,h5⟩ := final_balance g l c hf j₄ j₅
  exact conflict _ h h4 h5

end
end QS.PressurePlace.LiftJet.Line.Both
