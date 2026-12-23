module

public import QS.Proofs.TransverseEndZero
public import QS.Proofs.TransverseEndFaceAlg
public import QS.Data.TransverseEndFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Nonzero limiting KT distinct from one. Write P = KT−1 in the residue field. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

namespace ZeroFace

theorem left (w : ZeroFace z s J I L L (-L*P) (P+1))
    (h : Correct z) (n : P ≠ 0) (m : P+1 ≠ 0) : RegularZero z o := by
  rcases w.small.strict_or (-2) with ⟨Z,v⟩|⟨c,Z,l,u,nz,v⟩
  · exact w.regular (w.norm v) (w.bounded_shift rfl (mul_ne_zero (neg_ne_zero.mpr w.toSignAt.ne) n)
      (v.raise (by norm_num)))
  have d := w.data.signed_pair w.K w.mem w.tilt w.p v
  have q := edge_FaceFirstLeftSQ l u h.Q d w.data.flow w.top w.sq w.image
  have r := edge_FaceFirstLeftSC l u h.C d w.data.flow w.top w.sq w.image
  have t : (c:E)+2 ≠ 0 := by exact_mod_cast (show c+2 ≠ 0 by linarith)
  have g : 8*L*P*Z*(P+1)*((c:E)+2) ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) w.toSignAt.ne) n) nz) m) t
  rw [neg_mul,neg_mul,neg_mul,neg_mul,neg_mul] at q
  exact (first_left P (c:E) (by exact_mod_cast (show c+4 ≠ 0 by linarith))
    ((mul_eq_zero.mp q).resolve_left (neg_ne_zero.mpr g)) ((mul_eq_zero.mp r).resolve_left g)).elim

variable (w : ZeroFace z s J I L (L*(2*P+1)) (L*P) (P+1))
include w

private theorem rightFirst (h : Correct z) (n : P ≠ 0) (m : P+1 ≠ 0) :
    ∃ Z, s.Top (z.minus I) (-2) Z := by
  rcases w.small.strict_or (-2) with f|⟨c,Z,l,u,nz,v⟩
  · exact f
  have d := w.data.signed_pair w.K w.mem w.tilt w.p v
  have q := edge_FaceFirstRightSQ l u h.Q d w.data.flow w.top w.sq w.image
  have r := edge_FaceFirstRightSC l u h.C d w.data.flow w.top w.sq w.image
  have a := edge_FaceFirstRightSM l u h.M d w.data.flow w.top w.sq w.image
  have g : 8*L*P*Z*(P+1) ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) w.toSignAt.ne) n) nz) m
  rw [neg_mul,neg_mul,neg_mul,neg_mul] at q r
  exact (first_right P (c:E) n ((mul_eq_zero.mp q).resolve_left (neg_ne_zero.mpr g))
    ((mul_eq_zero.mp r).resolve_left (neg_ne_zero.mpr g)) ((mul_eq_zero.mp a).resolve_left g)).elim

private theorem rightReal (h : Correct z) (n : P ≠ 0) (m : P+1 ≠ 0) :
    z.c.I = 0 ∧ z.c.j = 0 ∧ s.Top (z.minus I) (-2) 0 := by
  obtain ⟨Z,v⟩ := w.rightFirst h n m
  have d := w.data.signed_pair w.K w.mem w.tilt w.p v
  have g : 8*P*(P+1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) n) m
  have q := (mul_eq_zero.mp (edge_FaceRealRightSQ h.Q d w.data.flow w.top w.sq w.image)).resolve_left g
  have r := (mul_eq_zero.mp (edge_FaceRealRightSC h.C d w.data.flow w.top w.sq w.image)).resolve_left g
  have e : L*P^2*Z = 0 := by linear_combination (r+(36*P+5)*q)/672
  have p := (mul_eq_zero.mp e).resolve_left (mul_ne_zero w.toSignAt.ne (pow_ne_zero _ n))
  rw [p] at q
  have k : s.real (-(z.c.I^2)) + L*s.real z.c.j = 0 := by
    rw [map_neg,map_pow]
    linear_combination q
  obtain ⟨i,j⟩ := s.real_sign w.image k
  exact ⟨by nlinarith,j,v.trans p⟩

private theorem rightSecond (h : Correct z) (n : P ≠ 0) (m : P+1 ≠ 0) :
    z.c.I = 0 ∧ z.c.j = 0 ∧ ∃ Z, s.Top (z.minus I) (-4) Z := by
  obtain ⟨i,j,t⟩ := w.rightReal h n m
  refine ⟨i,j,?_⟩
  rcases t.strict_or (-4) with f|⟨c,Z,l,u,nz,v⟩
  · exact f
  have d := w.data.signed_pair w.K w.mem w.tilt w.p v
  have q := edge_FaceSecondRightSQ l u i j h.Q d w.data.flow w.top w.sq w.image
  have r := edge_FaceSecondRightSC l u i j h.C d w.data.flow w.top w.sq w.image
  have a := edge_FaceSecondRightSM l u i j h.M d w.data.flow w.top w.sq w.image
  have g : 8*L*P*Z*(P+1) ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) w.toSignAt.ne) n) nz) m
  rw [neg_mul,neg_mul,neg_mul,neg_mul] at q r
  exact (first_right P (c:E) n ((mul_eq_zero.mp q).resolve_left (neg_ne_zero.mpr g))
    ((mul_eq_zero.mp r).resolve_left (neg_ne_zero.mpr g)) ((mul_eq_zero.mp a).resolve_left g)).elim

theorem right (h : Correct z) (n : P ≠ 0) (m : P+1 ≠ 0) : False := by
  obtain ⟨i,j,Z,v⟩ := w.rightSecond h n m
  have d := w.data.signed_pair w.K w.mem w.tilt w.p v
  have q := (mul_eq_zero.mp (edge_FaceEndRightSQ i j h.Q d w.data.flow w.top w.sq w.image)).resolve_left
    (mul_ne_zero (by norm_num) m)
  have r := (mul_eq_zero.mp (edge_FaceEndRightSC i j h.C d w.data.flow w.top w.sq w.image)).resolve_left
    (mul_ne_zero (by norm_num) m)
  have a := (mul_eq_zero.mp (edge_FaceEndRightSM i j h.M d w.data.flow w.top w.sq w.image)).resolve_left
    (mul_ne_zero (by norm_num) m)
  rw [i,j,map_zero] at r a
  exact face_end L P Z (s.real z.c.e) n q (by linear_combination r) (by linear_combination a)

omit w
theorem active (w : ZeroFace z s J I L X Y T) (h : Correct z) (v : T ≠ 0) (k : T ≠ 1) :
    RegularZero z o := by
  have n : T-1 ≠ 0 := sub_ne_zero.mpr k
  have m : T-1+1 ≠ 0 := by simpa using v
  rcases w.branches with r|r
  · apply left (z := z) (s := s) (J := J) (I := I) (L := L) _ h n m
    rw [sub_add_cancel,show -L*(T-1) = Y by rw [w.speed,r];ring]
    simpa only [r] using w
  apply False.elim
  apply right (z := z) (s := s) (J := J) (I := I) (L := L) _ h n m
  rw [sub_add_cancel,show L*(T-1) = Y by rw [w.speed,r];ring,
    show L*(2*(T-1)+1) = X by rw [r];ring]
  exact w

end ZeroFace

end

end QS.RankTransverse.V
