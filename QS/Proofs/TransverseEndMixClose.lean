module

public import QS.Proofs.TransverseEndMixIndicial
public import QS.Data.TransverseEndMixHigher
public import QS.Proofs.TransverseEndMixCoeff
public import QS.Proofs.TransverseEndDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Successive mixed trials exclude fractional errors through degree three. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J : F}
variable {l : ℚ} {Y U V W : E} {d : Mix}

variable {r : F} {g : ComplexChart z s J}

private theorem Scale.threeAt (q : ℚ) (x0 : s.Top x 0 0) (y0 : s.Top y 0 0) (r0 : s.Top r 0 0) :
    (∃ X Y Z, s.Top x q X ∧ s.Top y q Y ∧ s.Top r q Z) ∨
    ∃ c X Y Z, q < c ∧ c < 0 ∧ s.Top x c X ∧ s.Top y c Y ∧ s.Top r c Z ∧
      (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) := by
  rcases Scale.max_below x0 y0 q with ⟨X,Y,u,v⟩|⟨c,X,Y,l,g,u,v,n⟩
  · rcases r0.strict_or q with ⟨Z,w⟩|⟨b,Z,l,g,n,w⟩
    · exact Or.inl ⟨X,Y,Z,u,v,w⟩
    exact Or.inr ⟨b,0,0,Z,l,g,u.raise l,v.raise l,w,Or.inr (Or.inr n)⟩
  rcases s.split r c with ⟨Z,w⟩|⟨b,Z,a,m,w⟩
  · exact Or.inr ⟨c,X,Y,Z,l,g,u,v,w,n.imp_right Or.inl⟩
  exact Or.inr ⟨b,0,0,Z,l.trans a,w.lt r0 m,u.raise a,v.raise a,w,Or.inr (Or.inr m)⟩


theorem MixPoint.approx (f : MixPoint z s J Y g d.S) (h : Correct z) (k : d.Laws z)
    (p : 0 < l) (u : l ≤ 13/4) :
    ∃ U V W, Nonempty (MixJet z s J Y d l U V W) := by
  have a := f.normalizedK.sub (d.curv.top g f.param)
  have b := f.normalizedP.sub (d.velo.top g f.param)
  have c := ((f.param.mul f.spin).change (neg_add_cancel 1)).sub (d.spin.top g f.param)
  simp only [Mix.curv,map_div₀,map_neg,map_ofNat,sub_self] at a
  simp only [Mix.velo,map_ofNat,sub_self] at b
  simp only [Mix.spin,inv_mul_cancel_left₀ f.nz,sub_self] at c
  rcases Scale.threeAt (-l) a b c with ⟨U,V,W,x,y,t⟩|⟨m,U,V,W,i,j,x,y,t,n⟩
  · let w : CWindow z s J z.X⁻¹ l Y⁻¹ := ⟨g,f.param,inv_ne_zero f.nz,p,by linarith⟩
    refine ⟨U,V,W,⟨w,f,?_,?_,?_⟩⟩ <;> unfold CWindow.Scaled CWindow.Fits
    · rw [zpow_ofNat]; exact x
    · rw [zpow_one]; exact y
    rw [zpow_one]; exact t
  let win : CWindow z s J z.X⁻¹ (-m) Y⁻¹ :=
    ⟨g,f.param,inv_ne_zero f.nz,by linarith,by linarith⟩
  have z0 : Nonempty (MixJet z s J Y d (-m) U V W) := by
    refine ⟨win,f,?_,?_,?_⟩ <;> unfold CWindow.Scaled CWindow.Fits
    · rw [zpow_ofNat,neg_neg]; exact x
    · rw [zpow_one,neg_neg]; exact y
    rw [zpow_one,neg_neg]; exact t
  obtain ⟨b⟩ := z0
  obtain ⟨r,s,t⟩ := b.vanish h k (by linarith)
  exact (n.elim (· r) (fun x => x.elim (· s) (· t))).elim

structure Mix.Residual (d : Mix) (z : Jet F) : Prop where
  m1 : (MixJet.shapeM z d).b = 0
  m2 : (MixJet.shapeM z d).c = 0
  m3 : (MixJet.shapeM z d).d = 0
  n1 : (MixJet.shapeN z d).b = 0
  n2 : (MixJet.shapeN z d).c = 0

theorem MixPoint.test (f : MixPoint z s J Y g d.S) (h : Correct z) (k : d.Laws z) :
    d.Residual z := by
  obtain ⟨_,_,_,⟨a⟩⟩ := f.approx (l := 13/4) h k (by norm_num) le_rfl
  obtain ⟨_,_,_,⟨b⟩⟩ := f.approx (l := 5/2) h k (by norm_num) (by norm_num)
  obtain ⟨u,v,w⟩ := (a.seriesM h).coefficients (vanish_layerM h.M) (by norm_num)
  obtain ⟨x,y,_⟩ := (b.seriesN (by norm_num)).coefficients (vanish_layerN h.N) (by norm_num)
  exact ⟨u,v,w (by norm_num),x,y⟩

end

end QS.RankTransverse.V
