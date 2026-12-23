module

public import QS.Proofs.PlaceTiltLiftBothFirst
public import QS.Proofs.PlaceTiltLiftBothSolve
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Interpretation of the first K test, keeping real profiles
separate from the complex local amplitudes. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

open Formula Cert Face Rows
open scoped LaurentSeries WithZero ComplexConjugate

noncomputable section

def Δ (e : ℕ → ℂ) := e 27 - e 25
def w (e : ℕ → ℂ) := e 2*e 35
def profile (e : ℕ → ℂ) := 3*(e 32*e 3)+8*(Δ e)^2+4*e 30-e 26^2+3*(e 25-Δ e)

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {A S : ℂ} {b : Triple ℂ}

theorem first_eq (g : Ratio A S)
    (l : Chart h v x p Y e 0 0 k⁻¹ A (A*S) nil nil b 1 1 0 0) :
    FirstEqs S (e 2*b.X) (S*(e 2*b.U)) (e 2^2*e 26) (profile e)
      (e 25-Δ e) (Δ e) (w e) := by
  let a := pt e A S 1 nil nil b
  have hv : b.V = 2*b.X := by simpa [l.src.na,sub_eq_zero,one_add_one_eq_two] using l.ric
  have hfit : Model.Fit h x p Y atOne a e (Rep v 0 0 k⁻¹) := by
    refine l.fit (by simp [val]) (by simp [val]) (by simp [val]) (by simp [val])
      rfl rfl rfl rfl ?_ (g.par_first l.src)
    simp [Triple.atC,Bounded.elim,val,a,pt,point,one_add_one_eq_two,← hv]
  have hcheck {f : Formula} (hf : Rule.check rules₁ f = true) :=
    Rule.check_ok hf a l.src.inv (by
      simp [rules₁,checks,Rule.Good,a,pt,point,g.a]
      norm_num
      exact g.s)
  have hq := hcheck q_one
  have hc := hcheck c_one
  have hm := hcheck m_one
  have hn := hcheck n_one
  rw [val_subF,val_sc,val,hfit.vanish I.q_bound l.src.q,mul_zero,mul_zero,
    zero_sub,neg_eq_zero,val_sc,val] at hq
  rw [val_subF,val_sc,val,val,hfit.vanish I.c_bound l.src.C,mul_zero,mul_zero,mul_zero,
    zero_sub,neg_eq_zero,val_sc] at hc
  rw [val_subF,val_sc,val,hfit.vanish m_bound l.src.m,mul_zero,mul_zero,
    zero_sub,neg_eq_zero,val_sc,val] at hm
  rw [val_subF,val_sc,val,hfit.vanish n_bound l.src.n,mul_zero,mul_zero,
    zero_sub,neg_eq_zero,val_sc] at hn
  have ha : alpha.val a ≠ 0 := l.src.na
  norm_num [ha] at hq hc hm hn
  simp only [n₁,val_sc,val,hm,hq,mul_zero,add_zero] at hn
  unfold profile Δ w
  norm_num only [q₁,c₁,m₁,X,Both.Y,T,G,W,K,s,n,val_subF,val_sc,val_sqF,I.gap,val,a,pt,point,↓reduceIte]
    at hq hc hm hn
  constructor
  · linear_combination hq
  · linear_combination hc
  · linear_combination hm
  · linear_combination hn

def firstJet (e : ℕ → ℂ) (S : ℂ) : Triple ℂ :=
  ⟨-1237*S*e 35/433569,-2474*S*e 35/433569,-57352*e 35/1300707⟩

structure FirstProfile (e : ℕ → ℂ) : Prop where
  B : e 26 = 0
  G : profile e = g₁ (w e)
  K : e 25-Δ e = k₁ (w e)

theorem start (g : Ratio A S) (hr : RealParams e) (l : Base h v x p Y e A (A*S)) :
    FirstProfile e ∧ Chart h v x p Y e 0 0 k⁻¹ A (A*S) nil nil (firstJet e S) 1 1 0 0 := by
  obtain ⟨b,hb⟩ := levelOne l (free g)
  unfold RealParams at hr
  obtain ⟨h0,h1,h2,hG,hK⟩ := solve_first g (first_eq g hb)
    (by simp [profile,Δ,hr,map_ofNat]) (by simp [hr]) (by simp [w,hr])
  have hn := l.motion.nn
  have hx : b.X = -1237*S*e 35/433569 := by
    apply mul_left_cancel₀ hn
    unfold w at h1
    linear_combination h1
  have hu : b.U = -57352*e 35/1300707 := by
    apply mul_left_cancel₀ (mul_ne_zero g.ns hn)
    unfold w at h2
    linear_combination h2
  have hv : b.V = 2*b.X := by simpa [l.na,sub_eq_zero,one_add_one_eq_two] using hb.ric
  have he : b = firstJet e S := by
    cases b
    simp only [firstJet,Triple.mk.injEq] at *
    exact ⟨hx,by linear_combination hv + 2*hx,hu⟩
  rw [he] at hb
  exact ⟨⟨(mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hn),hG,hK⟩,hb⟩

end
end QS.PressurePlace.LiftJet.Line.Both
