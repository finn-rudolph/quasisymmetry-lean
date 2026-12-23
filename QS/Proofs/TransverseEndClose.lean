module

public import QS.Proofs.TransverseEndIndicial
public import QS.Proofs.TransverseEndDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Uniform precision through fourth order, including all fractional losses. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

variable {z : Jet F} {s : Scale o z.K E} {J r : F}
variable {j : ℚ} {Y U V W : E} {d : Trial}

theorem Scale.max_three (x0 : s.Top x 0 0) (y0 : s.Top y 0 0) (r0 : s.Top r 0 0) :
    (∃ X Y Z, s.Top x (-5) X ∧ s.Top y (-5) Y ∧ s.Top r (-5) Z) ∨
    ∃ c X Y Z, -5 < c ∧ c < 0 ∧ s.Top x c X ∧ s.Top y c Y ∧ s.Top r c Z ∧
      (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) := by
  rcases Scale.max_below x0 y0 (-5) with ⟨X,Y,u,v⟩|⟨c,X,Y,l,g,u,v,n⟩
  · rcases r0.strict_or (-5) with ⟨Z,w⟩|⟨b,Z,l,g,n,w⟩
    · exact Or.inl ⟨X,Y,Z,u,v,w⟩
    exact Or.inr ⟨b,0,0,Z,l,g,u.raise l,v.raise l,w,Or.inr (Or.inr n)⟩
  rcases s.split r c with ⟨Z,w⟩|⟨b,Z,a,m,w⟩
  · exact Or.inr ⟨c,X,Y,Z,l,g,u,v,w,n.imp_right Or.inl⟩
  exact Or.inr ⟨b,0,0,Z,l.trans a,w.lt r0 m,u.raise a,v.raise a,w,Or.inr (Or.inr m)⟩

def Trial.Close (d : Trial) (z : Jet F) (o : F → ℚ) : Prop :=
  OrdGe o (z.X⁻¹^2*z.K-d.curv.val z.X⁻¹) (-5*o z.X) ∧
  OrdGe o (z.X⁻¹*z.p-d.velo.val z.X⁻¹) (-5*o z.X) ∧
  OrdGe o (z.X⁻¹*z.T-d.spin.val z.X⁻¹) (-5*o z.X)

theorem PurePoint.close (f : PurePoint z s J Y d.y) (h : Correct z) (k : d.Laws z) :
    d.Close z o := by
  have a := (f.normalizedK k.inv).sub (d.curv.top f.param)
  have b := f.normalizedP.sub (d.velo.top f.param)
  have c := ((f.param.mul f.spin).change (neg_add_cancel 1)).sub (d.spin.top f.param)
  simp only [Trial.curv,sub_self] at a
  simp only [Trial.velo,map_ofNat,sub_self] at b
  simp only [Trial.spin,map_zero,mul_zero,sub_self] at c
  rcases Scale.max_three a b c with ⟨U,V,W,u,v,w⟩|⟨l,U,V,W,p,q,u,v,w,n⟩
  · have e : -5*o z.X = -s.m*(-5) := by rw [(f.tiltTop.exactOrder f.nz).2];ring
    unfold Trial.Close
    rw [e]
    exact ⟨u.ge,v.ge,w.ge⟩
  have win : Window s z.X⁻¹ (-l) Y⁻¹ := ⟨f.param,inv_ne_zero f.nz,by linarith,by linarith⟩
  have t : TestJet z s J Y d (-l) U V W := by
    refine ⟨f,k.inv,win,?_,?_,?_⟩ <;> unfold Window.Scaled Window.Fits
    · rw [zpow_ofNat,neg_neg];exact u
    · rw [zpow_one,neg_neg];exact v
    rw [zpow_one,neg_neg];exact w
  obtain ⟨i,j,k'⟩ := t.vanish h k
  exact (n.elim (· i) (fun r => r.elim (· j) (· k'))).elim

theorem PurePoint.weaker (f : PurePoint z s J Y d.y) (k : d.Laws z) (c : d.Close z o) :
    TestJet z s J Y d (5/2) 0 0 0 := by
  have w : Window s z.X⁻¹ (5/2) Y⁻¹ := ⟨f.param,inv_ne_zero f.nz,by norm_num,by norm_num⟩
  have e : -s.m*(-(5/2)) < -5*o z.X := by
    rw [(f.tiltTop.exactOrder f.nz).2]
    linarith [s.pos]
  refine ⟨f,k.inv,w,?_,?_,?_⟩ <;> unfold Window.Scaled Window.Fits
  · rw [zpow_ofNat];exact s.smallTop ⟨_,e,c.1⟩
  · rw [zpow_one];exact s.smallTop ⟨_,e,c.2.1⟩
  rw [zpow_one];exact s.smallTop ⟨_,e,c.2.2⟩

end

end QS.RankTransverse.V
