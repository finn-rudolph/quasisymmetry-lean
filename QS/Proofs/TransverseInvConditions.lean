module

public import QS.Data.TransverseInvEquations
public import QS.Proofs.TransverseInvAssemble

/-! The corrected V equations as hypotheses on a jet. Their derivation from the raw rows is in
TransverseInvCorrect. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F}

structure Correct (z : Jet F) : Prop extends Flow z where
  system : System z
  spin : z.G ≠ 0
  Q : z.Q = 0
  C : z.C = 0
  M : z.M = 0
  N : z.N = 0

theorem Correct.fixed (h : Correct z) (hk : z.D z.K = 0) : z.p = z.X := by
  have hk0 : z.K ≠ 0 := left_ne_zero_of_mul_eq_one h.unit
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h.dK.symm.trans hk)).resolve_left
    (mul_ne_zero two_ne_zero hk0))

theorem Correct.fixed_r (h : Correct z) (hk : z.D z.K = 0) : z.D z.r = 0 := by
  rw [h.dr, h.fixed hk, sub_self, mul_zero, neg_zero]

end

end QS.RankTransverse.V
