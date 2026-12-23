module

public import QS.Proofs.TransverseEndFastPole
public import QS.Data.TransverseEndFastSpinRows
public import QS.Proofs.TransverseInvDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two orders at a fast end fix a common coefficient. No choice of local parameter is retained. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

universe v
variable {F : Type v} {E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

theorem FastPoint.profile (w : FastPoint z s J 0 Y T) (h : Correct z)
    (x : s.Top z.X (-3) X) :
    8*z.c.higher 2 2 = 9*z.c.e-14 ∧ z.c.higher 4 0 = 0 ∧
      ∃ A B Z, FastSpin z s J X Y T A B 0 Z := by
  obtain ⟨A,B,f⟩ := w.noPole h
  have l : s.Top (z.D z.T) 1 0 := by
    simpa using w.data.diff w.data.T w.spin
  rcases l.strict_or (-1) with ⟨Z,t⟩|⟨a,Z,pa,ua,n,t⟩
  · have v : FastSpin z s J X Y T A B 0 Z := ⟨f,x,t.change (by ring)⟩
    refine ⟨?_,?_,_,_,_,v⟩
    · apply s.real.injective
      rw [map_mul,map_sub,map_mul,map_ofNat,map_ofNat,map_ofNat]
      linear_combination 2*(fastBaseC h v)/3
    apply s.real.injective
    rw [map_zero]
    linear_combination (fastBaseM h v)/72
  have v : FastSpin z s J X Y T A B (a+1) Z := ⟨f,x,t.change (by ring)⟩
  have ne : ((a+1:ℚ) : E) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  have ne' : ((a+1:ℚ) : E)+1 ≠ 0 := by
    rw [show ((a+1:ℚ) : E)+1 = ((a+1+1:ℚ) : E) by push_cast;ring]
    exact Rat.cast_ne_zero.mpr (by linarith)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) w.nz) n) ne) ne' (fastOpenC h v (by linarith) (by linarith))).elim

variable {u : F} {θ σ : ℚ}

theorem PlaceData.fastProfile (d : PlaceData z o J u θ σ) (h : Correct z) (hk : o z.K < 0)
    (x : OrdGe o z.X 0) (l : ¬ OrdGe o (z.p-z.X) 0) :
    8*z.c.higher 2 2 = 9*z.c.e-14 ∧ z.c.higher 4 0 = 0 ∧
    OrdGe o z.T 0 ∧ θ = -o z.K/2 ∧ Higher o z.X 0 ∧ OrdGe o z.X (-3*o z.K/2) ∧
    ∃ (E : Type v) (_ : Field E) (_ : CharZero E) (s : Scale o z.K E) (X Y T A B Z : E),
      FastSpin z s J X Y T A B 0 Z := by
  obtain ⟨E,f,c,s,Y,m,k,n,w⟩ := d.infinityScale hk
  obtain ⟨X,v⟩ := s.coeffAtZero x
  have pt : 0 < θ := by
    by_contra! a
    exact l (Or.inr (by rw [d.speed_order hk.ne]; linarith))
  obtain ⟨e,y,t⟩ := w.fast h k n (div_pos pt s.pos) v d.imag
  have eq : θ = s.m := by simpa using (div_eq_iff s.pos.ne').mp e
  rw [e] at w
  obtain ⟨T,r⟩ := s.coeffAtZero t
  have g : FastPoint z s J X Y T := ⟨w,k,v,r,y,n⟩
  have q := g.vanish h
  subst X
  have a := g.vanish_ord h
  have b := d.fast_tilt hk (eq.trans m) a t
  obtain ⟨U,u⟩ := s.bound (x := z.X) (a := -3) (by rw [m,show -(-o z.K/2)*(-3) = -3*o z.K/2 by ring];exact b)
  obtain ⟨q,r,A,B,Z,g⟩ := g.profile h u
  exact ⟨q,r,t,eq.trans m,a,b,E,f,c,s,U,Y,T,A,B,Z,g⟩

end

end QS.RankTransverse.V
