module

public import QS.Proofs.TransverseInvConditions
import QS.Data.TransverseInvN

/-! Corrected V rows. The two other degree-four raw rows are retained through System for use in
the bounded case. The four identities come from QS.Data.TransverseInvCorrections and
QS.Data.TransverseInvN (see `gen/transverse/correct.py`). -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F}

theorem Flow.correct (h : Flow z) (s : System z) (hg : z.G ≠ 0) : Correct z := by
  have h20 := h.val_R20.symm.trans s.row20
  have h32 := h.val_R32.symm.trans s.row32
  have h30 := h.val_R30.symm.trans s.row30
  have h43 := h.val_R43.symm.trans s.row43
  have q : z.Q = 0 := by rw [← h.identity_Q, h20, mul_zero]
  have q' : z.Qd = 0 := by rw [← h.diff_Q, q, h.der.zero]
  have q'' : z.Qdd = 0 := by rw [← h.diff_Qd, q', h.der.zero]
  have q''' : z.Qddd = 0 := by rw [← h.diff_Qdd, q'', h.der.zero]
  have c : z.C = 0 := by
    rw [← h.identity_C]
    simp only [h32, q, q', q'', mul_zero, zero_add]
  have c' : z.Cd = 0 := by rw [← h.diff_C, c, h.der.zero]
  have m : z.M = 0 := by
    rw [← h.identity_M]
    simp only [h30, h32, q, q', q'', mul_zero, zero_add]
  have m' : z.Md = 0 := by rw [← h.diff_M, m, h.der.zero]
  refine ⟨h,s,hg,q,c,m,?_⟩
  rw [← h.identity_N]
  simp only [h43, q, q', q'', q''', c, c', m, m', mul_zero, zero_add]

theorem Germ.correct [CharZero (LaurentSeries ℂ)] {u : Jet ℝ⟦X⟧} (h : Germ u) : Correct (complexJet u) :=
  Flow.correct ⟨h.systemC.toRates,complex_deriv u⟩ h.systemC h.spinC

end

end QS.RankTransverse.V
