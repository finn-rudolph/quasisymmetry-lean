module

public import QS.Proofs.TransverseEndFast
public import QS.Proofs.TransverseEndSetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Use the two polynomial defects of the speed at a fast point. Their derivatives and orders stay in the original curve. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

def Jet.rate (z : Jet F) := z.p-z.X
def Jet.defA (z : Jet F) := z.D z.rate-z.rate^2
def Jet.defB (z : Jet F) := z.K+4*z.rate^2

theorem Flow.dRate (h : Flow z) : z.D z.rate = z.rate^2+z.defA := by
  rw [Jet.defA];ring

theorem Flow.dDefB (h : Flow z) : z.D z.defB = 2*z.rate*z.defB + 8*z.rate*z.defA := by
  rw [Jet.defB,h.der.add,h.der.mul,h.der.ofNat,h.der.pow,h.dRate,h.dK]
  push_cast
  change 2*z.K*z.rate + _ = _
  ring

theorem Scale.max_below {x y : F} (h : s.Top x b 0) (g : s.Top y b 0) (a : ℚ) :
    (∃ X Y, s.Top x a X ∧ s.Top y a Y) ∨
    ∃ c X Y, a < c ∧ c < b ∧ s.Top x c X ∧ s.Top y c Y ∧ (X ≠ 0 ∨ Y ≠ 0) := by
  rcases h.strict_or a with ⟨U,u⟩|⟨d,U,l,r,n,u⟩
  · rcases g.strict_or a with ⟨V,v⟩|⟨d,V,l,r,n,v⟩
    · exact Or.inl ⟨U,V,u,v⟩
    exact Or.inr ⟨d,0,V,l,r,u.raise l,v,Or.inr n⟩
  rcases s.split y d with ⟨V,v⟩|⟨e,V,p,m,v⟩
  · exact Or.inr ⟨d,U,V,l,r,u,v,Or.inl n⟩
  exact Or.inr ⟨e,0,V,l.trans p,v.lt g m,u.raise p,v,Or.inr m⟩

structure FastPoint (z : Jet F) (s : Scale o z.K E) (J : F) (X Y T : E) : Prop where
  data : EndJet z s J 1 Y
  K : s.Top z.K 2 1
  tilt : s.Top z.X 0 X
  spin : s.Top z.T 0 T
  sq : 4*Y^2+1 = 0
  nz : Y ≠ 0

namespace FastPoint

variable (w : FastPoint z s J X Y T)
include w

theorem rate : s.Top z.rate 1 Y := w.data.speedInf w.K

theorem rate_mem : z.rate ∈ z.curve J := sub_mem w.data.p w.data.X

theorem memA : z.defA ∈ z.curve J :=
  sub_mem (w.data.closed _ w.rate_mem) (pow_mem w.rate_mem _)

theorem memB : z.defB ∈ z.curve J :=
  add_mem (IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states]))
    (mul_mem (by norm_num) (pow_mem w.rate_mem _))

theorem defectA : s.Top z.defA 2 0 :=
  ((w.data.diff w.rate_mem w.rate).sub ((w.rate.pow 2).change (by norm_num))).change
    (by norm_num) |>.trans (by push_cast;ring)

theorem defectB : s.Top z.defB 2 0 :=
  (w.K.add ((s.num 4).times ((w.rate.pow 2).change (by norm_num)))).trans (by linear_combination w.sq)

theorem relation (ha : s.Top z.defA a A) (hb : s.Top z.defB a B) :
    (a:E)*B=2*B+8*A := by
  have q := w.data.diff w.memB hb
  have t := (((s.num 2).times (w.rate.mul hb)).add
    ((s.num 8).times (w.rate.mul ha))).change (show 1+a=a+1 by ring)
  have e := q.eq_of_eq t (by rw [w.data.flow.dDefB]; ring)
  apply mul_left_cancel₀ w.nz
  linear_combination e

theorem derivative : s.Top (z.D z.X) 0 (X^2) := by
  have r := w.K.recip w.data.flow.unit
  rw [w.data.flow.dX]
  have x := (w.tilt.pow 2).change (show ((2:ℕ):ℚ)*0=0 by norm_num)
  have e := x.addLow (((s.num 2).times r).mul w.spin) (by norm_num)
  exact (e.sub ((r.pow 2).raise (by norm_num))).trans (sub_zero _)

theorem ordinary : PairTop z s z.X z.p z.T 2 0 1 1 0 X Y Y T := by
  have p := (w.data.speedInf w.K).addLow w.tilt (by norm_num)
  rw [sub_add_cancel] at p
  exact w.data.pair w.K w.tilt p w.spin

end FastPoint

end

end QS.RankTransverse.V
