module

public import QS.Proofs.TransverseEndGrowth
public import QS.Data.TransverseEndSignedSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At a pole of K with regular tilt, the only divergent speed is linear, with bounded spin. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

private theorem inf_speed_exclusion (d : EndJet z s J b Y) (h : Correct z)
    (hk : s.Top z.K 2 1) (n : Y ≠ 0) (pb : 1 < b)
    (x : s.Top z.X 0 X) (j : J^2 = -1) : False := by
  have x' := x.raise (by linarith : 0 < b)
  obtain ⟨Z,t⟩ := d.spinInf h hk n (by linarith) x'
  rw [max_eq_left pb.le] at t
  have p := d.plusInf hk x'
  obtain ⟨I,L,sg,sm⟩ := chooseSign j p t (d.cancelInf h hk n pb x' t)
  rw [zero_add] at p
  have v := x.sub ((sg.top.times (hk.recip h.unit)).raise (by norm_num : -(2:ℚ)<0))
  rcases sm.strict_or (2-b) with ⟨T,w⟩|⟨c,T,l,u,nt,w⟩
  · have zt := d.signed_pair hk sg.mem v p w
    have nb : (b:E) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
    have q := (mul_eq_zero.mp (edge_InfSpeedEndShiftQ pb h.Q zt d.flow sg.top sg.sq)).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ n)) nb)
    have r := (mul_eq_zero.mp (edge_InfSpeedEndShiftC pb h.C zt d.flow sg.top sg.sq)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) sg.ne) (pow_ne_zero _ n))
    have e : (b:E)*(b+1)*(b+2) = 0 := by
      linear_combination ((b:E)^3+4*b^2-3*b-4)*q - r
    exact (mul_ne_zero (mul_ne_zero nb
      (by exact_mod_cast (show b+1 ≠ 0 by linarith)))
      (by exact_mod_cast (show b+2 ≠ 0 by linarith))) e
  have q := edge_InfSpeedShiftQ pb u l h.Q (d.signed_pair hk sg.mem v p w) d.flow sg.top sg.sq
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nt) (pow_ne_zero _ n))
    (by exact_mod_cast (show b+c ≠ 0 by linarith)))
    (by exact_mod_cast (show 2*b+c-2 ≠ 0 by linarith))) q

theorem EndJet.fast (d : EndJet z s J b Y) (h : Correct z)
    (hk : s.Top z.K 2 1) (n : Y ≠ 0) (pb : 0 < b)
    (x : s.Top z.X 0 X) (j : J^2 = -1) :
    b = 1 ∧ 4*Y^2+1 = 0 ∧ OrdGe o z.T 0 := by
  have le : b ≤ 1 := le_of_not_gt (inf_speed_exclusion d h hk n · x j)
  obtain ⟨Z,t⟩ := d.spinInf h hk n pb (x.raise pb)
  rw [max_eq_right le] at t
  have p := (d.speedInf hk).addLow x pb
  rw [sub_add_cancel] at p
  have u := d.pair hk (x.raise pb) p t
  have y := pow_ne_zero 2 n
  rcases le.eq_or_lt with e|l
  · subst b
    have q := (mul_eq_zero.mp (edge_UnitfastQ h.Q u)).resolve_left (mul_ne_zero two_ne_zero y)
    have r := edge_UnitfastC h.C u
    have z0 : Z = 0 := by
      apply mul_left_cancel₀ y
      linear_combination r/72 - Z*Y^2*q/3
    rw [z0,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at q
    refine ⟨rfl,q,?_⟩
    rw [z0] at t
    rcases t.strict_or 0 with ⟨_,f⟩ | ⟨c,V,l,u,nv,f⟩
    · exact f.zero_ge
    have g := (mul_eq_zero.mp (edge_LowfastC l u h.C (d.pair hk x p f))).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) nv) y)
    have eq : (c:E)*(c+2)*(c+3) = 0 := by
      linear_combination ((c:E)^3+6*c^2+5*c-16)*q - g
    exact ((mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.mpr l.ne')
      (by exact_mod_cast (show c+2 ≠ 0 by linarith)))
      (by exact_mod_cast (show c+3 ≠ 0 by linarith))) eq).elim
  · have q := (mul_eq_zero.mp (edge_SubfastQ pb l h.Q u)).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero y) (Rat.cast_ne_zero.mpr pb.ne'))
    have nz : Z ≠ 0 := by intro e; rw [e] at q; norm_num at q
    have r := (mul_eq_zero.mp (edge_SubfastC pb l h.C u)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) nz) y)
    have eq : (b:E)+3 = 0 := by linear_combination r/3 - (4*b/3)*q
    exact ((show (b:E)+3 ≠ 0 by exact_mod_cast (show b+3 ≠ 0 by linarith)) eq).elim

end

end QS.RankTransverse.V
