module

public import QS.Proofs.TransverseEndGrowth
public import QS.Data.TransverseEndCancel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Cancellation for very large tilt. At zero the jumps b−2, −b and −3b/2 in pole weights require separate tests. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

theorem Scale.real_sign (s : Scale o K E) {a b : ℝ} (im : L^2 = -1)
    (e : s.real a + L*s.real b = 0) : a = 0 ∧ b = 0 := by
  have r : a^2+b^2 = 0 := by
    apply s.real.injective
    rw [map_add,map_pow,map_pow,map_zero]
    linear_combination (s.real a-L*s.real b)*e + (s.real b)^2*im
  exact ⟨by nlinarith [sq_nonneg b],by nlinarith [sq_nonneg a]⟩

structure LargeSign (z : Jet F) (s : Scale o z.K E) (J I : F) (L : E)
    (k b : ℚ) (Y : E) : Prop extends SignAt z s J I L where
  data : EndJet z s J b Y
  K : s.Top z.K k 1
  tilt : s.Top z.X b (Y*(b:E))
  nz : Y ≠ 0
  small : s.Top (z.minus I) b 0

theorem EndJet.largeInf (d : EndJet z s J b Y) (h : Correct z) (hk : s.Top z.K 2 1)
    (n : Y ≠ 0) (pb : 1 < b) (x : s.Top z.X b ((b:E)*Y)) (j : J^2 = -1) :
    ∃ I L, LargeSign z s J I L 2 b Y := by
  obtain ⟨Z,t⟩ := d.spinInf h hk n (by linarith) x
  rw [max_eq_left pb.le] at t
  obtain ⟨I,L,sg,sm⟩ := chooseSign j (d.plusInf hk x) t (d.cancelInf h hk n pb x t)
  exact ⟨I,L,sg,d,hk,x.trans (mul_comm _ _),n,sm⟩

theorem EndJet.largeZer (d : EndJet z s J b Y) (h : Correct z) (hk : s.Top z.K (-2) 1)
    (n : Y ≠ 0) (pb : 2 < b) (x : s.Top z.X b ((b:E)*Y)) (j : J^2 = -1) :
    ∃ I L, LargeSign z s J I L (-2) b Y := by
  obtain ⟨Z,t⟩ := d.spinZer h hk n pb x
  obtain ⟨I,L,sg,sm⟩ := chooseSign j (d.plusZer hk x) t (d.cancelZer h hk n pb x t)
  exact ⟨I,L,sg,d,hk,x.trans (mul_comm _ _),n,sm⟩

namespace LargeSign

variable (q : LargeSign z s J I L 2 b Y)
include q

theorem atInf (w : s.Top (z.minus I) c T) :
    PairTop z s z.X z.p (z.minus I) 2 b b b c (Y*(b:E)) Y (Y*((b:E)+1)) T :=
  q.data.signed_pair q.K q.mem q.tilt ((q.data.plusInf q.K q.tilt).trans (by ring)) w

theorem lastInf (h : Correct z) (pb : 1 < b) : ∃ T, s.Top (z.minus I) (2-b) T := by
  rcases q.small.strict_or (2-b) with f|⟨c,Z,l,u,nz,v⟩
  · exact f
  have e := edge_InfFirstSQ pb u l h.Q (q.atInf v) q.data.flow q.top q.sq
  exfalso
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) nz) (pow_ne_zero _ q.nz))
      (by exact_mod_cast (show b+1 ≠ 0 by linarith)))
      (by exact_mod_cast (show 3*b+2*c ≠ 0 by linarith)))
      (by exact_mod_cast (show b-c+2 ≠ 0 by linarith))) e

omit q
variable (w : LargeSign z s J I L (-2) b Y)
include w

theorem atZer (sm : s.Top (z.minus I) c T) :
    PairTop z s z.X z.p (z.minus I) (-2) b b b c (Y*(b:E)) Y (Y*((b:E)-1)) T :=
  w.data.signed_pair w.K w.mem w.tilt ((w.data.plusZer w.K w.tilt).trans (by ring)) sm

private theorem firstZer (h : Correct z) (pb : 2 < b) : ∃ T, s.Top (z.minus I) (-b) T := by
  rcases w.small.strict_or (-b) with f|⟨c,Z,l,u,nz,v⟩
  · exact f
  have e := edge_ZerFirstSQ pb u l h.Q (w.atZer v) w.data.flow w.top w.sq
  have m : (b:E)-1 ≠ 0 := by exact_mod_cast (show b-1 ≠ 0 by linarith)
  have r := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) nz) (pow_ne_zero _ w.nz)) m)
    (by exact_mod_cast (show 3*b+2*c ≠ 0 by linarith)))
  have f : b-c-2 = 0 := by exact_mod_cast r
  have t := edge_ZerJumpSC pb h.C (w.atZer (v.change (show c=b-2 by linarith))) w.data.flow w.top w.sq
  exfalso
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) w.toSignAt.ne) nz) (pow_ne_zero _ w.nz)) m)
    (by exact_mod_cast (show 3*b-2 ≠ 0 by linarith)))
    (by exact_mod_cast (show 3*b^2+8*b-4 ≠ 0 by nlinarith))) t

private theorem realZer (h : Correct z) (pb : 2 < b) :
    z.c.I = 0 ∧ z.c.j = 0 ∧ s.Top (z.minus I) (-b) 0 := by
  obtain ⟨Z,v⟩ := w.firstZer h pb
  have m : (b:E)-1 ≠ 0 := by exact_mod_cast (show b-1 ≠ 0 by linarith)
  have n : (b:E) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  have q0 := edge_ZerRealitySQ pb h.Q (w.atZer v) w.data.flow w.top w.sq
  have c0 := edge_ZerRealitySC pb h.C (w.atZer v) w.data.flow w.top w.sq
  have r := (mul_eq_zero.mp q0).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ w.nz)) n) m)
  have t := (mul_eq_zero.mp c0).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ w.nz)) n) m)
  have l : L*Y*(b:E)*(3*(b:E)-2)*Z = 0 := by
    linear_combination (t + L*((b:E)+1)*r - ((b:E)+1)*s.real z.c.j*w.image)/7
  have z0 := (mul_eq_zero.mp l).resolve_left (mul_ne_zero
    (mul_ne_zero (mul_ne_zero w.toSignAt.ne w.nz) n)
    (by exact_mod_cast (show 3*b-2 ≠ 0 by linarith)))
  rw [z0] at r
  have i : s.real (-(z.c.I^2)) + L*s.real z.c.j = 0 := by
    rw [map_neg,map_pow]
    linear_combination r
  obtain ⟨a,j⟩ := s.real_sign w.image i
  exact ⟨by nlinarith,j,v.trans z0⟩

theorem lastZer (h : Correct z) (pb : 2 < b) :
    z.c.I = 0 ∧ z.c.j = 0 ∧ ∃ T, s.Top (z.minus I) (-b-2) T := by
  obtain ⟨i,j,m⟩ := w.realZer h pb
  refine ⟨i,j,?_⟩
  rcases m.strict_or (-b-2) with f|⟨c,Z,l,u,nz,v⟩
  · exact f
  have e := edge_ZerSecondSQ pb u l i j h.Q (w.atZer v) w.data.flow w.top w.sq
  have a : (b:E)-1 ≠ 0 := by exact_mod_cast (show b-1 ≠ 0 by linarith)
  have n : (b:E) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  have r := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (by exact_mod_cast (show b-c-2 ≠ 0 by linarith)))).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nz) (pow_ne_zero _ w.nz)) a)
  have f : 3*b+2*c = 0 := by exact_mod_cast r
  have t := edge_ZerHalfSC pb (by linarith) i j h.C (w.atZer
    (v.change (show c = -3*b/2 by linarith))) w.data.flow w.top w.sq
  exfalso
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) w.toSignAt.ne) nz) (pow_ne_zero _ w.nz))
    (pow_ne_zero _ n)) a) (by exact_mod_cast (show 13*b-8 ≠ 0 by linarith))) t

end LargeSign

end

end QS.RankTransverse.V
