module

public import QS.Proofs.TransverseEndDet
public import QS.Proofs.TransverseEndAtZero
public import QS.Proofs.TransverseEndResidue
public import QS.Proofs.TransverseEndSetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! First restrictions at zero curvature and the drift test for a bounded shifted tilt. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

def RegularZero (z : Jet F) (o : F → ℚ) : Prop :=
  OrdGe o z.G 0 ∧ ∃ I, I^2 = -1 ∧ OrdGe o (z.K*z.X-I) (o z.K)

theorem EndJet.zeroTilt (d : EndJet z s J b Y) (h : Correct z)
    (hk : s.Top z.K (-2) 1) (n : Y ≠ 0) (j : J^2 = -1) :
    ∃ X, s.Top z.X 2 X := by
  rcases s.split z.X 2 with v|⟨a,X,p,m,t⟩
  · exact v
  obtain ⟨e,r,_⟩ := d.large h hk n (Or.inr ⟨rfl,p⟩) (by linarith) t m
  subst a X
  obtain ⟨I,L,w⟩ := d.largeZer h hk n p t j
  exact (w.noZer h p).elim

theorem EndJet.restrictZero (d : EndJet z s J b Y) (h : Correct z)
    (hk : s.Top z.K (-2) 1) (n : Y ≠ 0) (j : J^2 = -1) :
    b ≤ 2 ∧ ∃ I L X U T, ZeroFace z s J I L X U T := by
  obtain ⟨X,x⟩ := d.zeroTilt h hk n j
  have l := d.zeroSpeed h hk n x j
  refine ⟨l,?_⟩
  rcases l.eq_or_lt with rfl|r
  · obtain ⟨I,L,T,w⟩ := d.zeroFace h hk x j
    exact ⟨I,L,X,Y,T,w⟩
  obtain ⟨I,L,T,w⟩ := (d.weaken r).zeroFace h hk x j
  exact ⟨I,L,X,0,T,w⟩

namespace ZeroFace

variable (w : ZeroFace z s J I L X Y T)
include w

theorem p : s.Top z.p 2 (L*T) :=
  (w.data.plusZer w.K w.tilt).trans (by rw [w.speed];ring)

theorem plus : s.Top (z.plus I) 2 (2*L*T) :=
  (w.p.add (w.top.times w.spin)).trans (by ring)

theorem norm {Z : E} (q : s.Top (z.minus I) (-2) Z) : OrdGe o z.G 0 := by
  rw [← z.split_G w.sq]
  exact ((w.plus.mul q).change (by norm_num : (2:ℚ)+ -2=0)).zero_ge

theorem regular (g : OrdGe o z.G 0) (x : OrdGe o (z.X-I*z.r) 0) : RegularZero z o := by
  obtain ⟨Z,t⟩ := s.coeffAtZero x
  have v := (w.K.mul t).change (show -(2:ℚ)+0= -2 by ring)
  have e : z.K*(z.X-I*z.r) = z.K*z.X-I := by linear_combination -I*w.data.flow.unit
  rw [e] at v
  exact ⟨g,I,w.sq,by rw [(w.K.exactOrder one_ne_zero).2]; exact v.ge⟩

theorem shifted (r : X = L) : s.Top (z.X-I*z.r) 2 0 := by
  have t := (w.K.recip w.data.flow.unit).change (show -(-(2:ℚ))=2 by norm_num)
  exact (w.tilt.sub (w.top.times t)).trans (by rw [r];ring)

theorem bounded_shift {Z : E} (r : X = L) (n : Y ≠ 0) (q : s.Top (z.minus I) 0 Z) :
    OrdGe o (z.X-I*z.r) 0 := by
  rcases (w.shifted r).strict_or 0 with ⟨U,t⟩|⟨a,U,pa,l,m,t⟩
  · exact t.zero_ge
  have v := w.toSignAt.drift w.data w.K t l
  have f := v.le q (div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.mpr pa.ne') n) m)
      (neg_ne_zero.mpr w.toSignAt.ne)) two_ne_zero)
  exfalso
  linarith

end ZeroFace

end

end QS.RankTransverse.V
