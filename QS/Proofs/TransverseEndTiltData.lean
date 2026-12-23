module

public import QS.Data.TransverseEndPivot
public import QS.Proofs.TransverseEndGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Profile consequence of the highest coefficient of M. The amplitude of T at weight one can vanish. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

structure Growing (z : Jet F) (s : Scale o z.K E) (J : F) (b : ℚ) (Y : E) : Prop where
  data : EndJet z s J b Y
  K : s.Top z.K 2 1
  pos : 0 < b
  nz : Y ≠ 0
  tilt : s.Top z.X b ((b:E)*Y)

namespace Growing

variable (w : Growing z s J b Y)
include w

theorem pair (t : s.Top z.T c T) :
    PairTop z s z.X z.p z.T 2 b b b c (Y*(b:E)) Y (Y*((b:E)+1)) T :=
  w.data.pair w.K (w.tilt.trans (mul_comm _ _)) ((w.data.plusInf w.K w.tilt).trans (by ring)) t

theorem crossProfile (h : Correct z) (l : b ≤ 1) :
    z.c.higher 1 3 = z.c.e*z.c.j/4 := by
  obtain ⟨Z,t⟩ := w.data.spinInf h w.K w.nz w.pos w.tilt
  have p : -9*Y^3*(b:E)^3*(4*s.real (z.c.higher 1 3)-s.real z.c.e*s.real z.c.j) = 0 := by
    rw [max_eq_right l] at t
    exact edge_PiSmallM w.pos l h.M (w.pair t)
  have r := (mul_eq_zero.mp p).resolve_left (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ w.nz)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr w.pos.ne')))
  apply s.real.injective
  rw [map_div₀,map_mul,map_ofNat]
  linear_combination r/4

theorem of_first (h : Correct z) (l : b ≤ 1) :
    ∃ T, s.Top z.T 1 T := by
  simpa only [max_eq_right l] using w.data.spinInf h w.K w.nz w.pos w.tilt

end Growing

end

end QS.RankTransverse.V
