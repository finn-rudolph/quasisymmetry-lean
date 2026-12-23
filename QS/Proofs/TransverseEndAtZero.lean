module

public import QS.Proofs.TransverseEndGrowth
public import QS.Data.TransverseEndSignedSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At a zero of K the speed cannot outrun 1/K when KX is regular. Retain the exceptional signed exponent -b for C. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

private theorem zer_speed_signed (d : EndJet z s J b Y) (h : Correct z)
    (hk : s.Top z.K (-2) 1) (n : Y ≠ 0) (pb : 2 < b)
    (sg : SignAt z s J I L) (p : s.Top z.p b (-Y))
    (x : s.Top (z.X-I*z.r) 0 X) (sm : s.Top (z.minus I) b 0) : False := by
  have nb : (b:E) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  rcases sm.strict_or (-b-2) with ⟨T,w⟩|⟨c,T,l,u,nt,w⟩
  · have zt := d.signed_pair hk sg.mem x p w
    have q := (mul_eq_zero.mp (edge_ZerSpeedEndShiftQ pb h.Q zt d.flow sg.top sg.sq)).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ n)) nb)
    have r := (mul_eq_zero.mp (edge_ZerSpeedEndShiftC pb h.C zt d.flow sg.top sg.sq)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) sg.ne) (pow_ne_zero _ n))
    have e : (b:E)*((b:E)-1)*((b:E)-2) = 0 := by
      linear_combination r - ((b:E)^3-4*(b:E)^2-3*(b:E)+4)*q
    exact (mul_ne_zero (mul_ne_zero nb
      (by exact_mod_cast (show b-1 ≠ 0 by linarith)))
      (by exact_mod_cast (show b-2 ≠ 0 by linarith))) e
  have q := edge_ZerSpeedShiftQ pb u (by linarith : -2-b < c) h.Q (d.signed_pair hk sg.mem x p w)
    d.flow sg.top sg.sq
  have eq := (mul_eq_zero.mp ((mul_eq_zero.mp q).resolve_right
    (by exact_mod_cast (show 2*b+c+2 ≠ 0 by linarith)))).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) nt) (pow_ne_zero _ n))
  have ec : b+c = 0 := by exact_mod_cast eq
  have r := edge_ZerSpeedTieShiftC pb h.C (d.signed_pair hk sg.mem x p
    (w.change (show c = -b by linarith))) d.flow sg.top sg.sq
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) sg.ne)
    nt) (pow_ne_zero _ n)) (pow_ne_zero _ nb))
    (by exact_mod_cast (show b-2 ≠ 0 by linarith))) r

theorem EndJet.zeroSpeed (d : EndJet z s J b Y) (h : Correct z)
    (hk : s.Top z.K (-2) 1) (n : Y ≠ 0)
    (x : s.Top z.X 2 X) (j : J^2 = -1) : b ≤ 2 := by
  by_contra! pb
  have x' := x.raise pb
  have p := (d.speedZero hk).addLow x pb
  rw [sub_add_cancel] at p
  have t := d.spinTop hk x pb.le (by linarith)
  rw [if_neg pb.ne,sub_zero] at t
  have u := (t.change (show 2+b+ -2 = b by ring)).trans (show X*(((2:ℚ):E)*Y)/2 = X*Y by
    push_cast; ring)
  have m := d.cancelZer h hk n pb x' u
  rw [zero_sub] at m
  obtain ⟨I,L,sg,sm⟩ := chooseSign j p u m
  have w := p.sub (sg.top.times u)
  have r := w.unique sm
  have e : X = L := by
    apply mul_left_cancel₀ n
    linear_combination L*r + X*Y*sg.image
  have l := sg.top.times ((hk.recip h.unit).change (show -(-(2:ℚ)) = 2 by ring))
  have z0 := (x.sub l).trans (show X-L*1 = 0 by rw [e];ring)
  rcases z0.strict_or 0 with ⟨U,f⟩|⟨a,U,l',u',nu,f⟩
  · exact zer_speed_signed d h hk n pb sg p f sm
  have v := (sg.drift d hk f (by linarith)).change (show a+b+ -2 = a+b-2 by ring)
  have q := edge_ZerTiltSpeedShiftQ pb l' u' h.Q (d.signed_pair hk sg.mem f p v) d.flow sg.top sg.sq
  have nz := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.mpr l'.ne')
    n) nu) (neg_ne_zero.mpr sg.ne)) two_ne_zero
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nz) (pow_ne_zero _ n))
    (by exact_mod_cast (show a+3*b ≠ 0 by linarith)))
    (by exact_mod_cast (show a+2*b-2 ≠ 0 by linarith))) q

end

end QS.RankTransverse.V
