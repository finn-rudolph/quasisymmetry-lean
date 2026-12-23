module

public import QS.Proofs.TransverseCenterRightCompare
import Mathlib.Tactic.Ring

/-! Recover the four scalar residuals. The last is a combination of
N and the logarithmic derivative of M, so hV cancels. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Right.Compute

open QS.Cert QS.PressurePlace QS.PressurePlace.SeriesJet
open QS.ParticularAlg.Fast.Branch.Signed.StarSeries PowerSeries

noncomputable section

variable {K : Type} [Field K] [CharZero K]

theorem unweight (u : ℕ → K) {a b : Value} {k : ℤ} (hk : k ≠ 0)
    (e : a.equal (weighted k b) = true) (h : a.ok = true → a.eval u = 0) :
    b.ok = true ∧ b.eval u = 0 := by
  obtain ⟨l,r,v⟩ := Value.equal_spec u e
  rw [h l,weighted_eval _ _ _ r] at v
  exact ⟨weighted_ok r,(mul_eq_zero.mp v.symm).resolve_left (by exact_mod_cast hk)⟩

theorem weigh (u : ℕ → K) {a : Value} {k : ℤ} (h : a.ok = true → a.eval u = 0)
    (l : (weighted k a).ok = true) : (weighted k a).eval u = 0 := by
  rw [weighted_eval _ _ _ l,h (weighted_ok l),mul_zero]

theorem equations (q : check = true) {i : Input K} (t : Tests i) (hx : coeff 2 i.x ≠ 0) :
    right3.val (params i) = 0 ∧ right4.val (params i) = 0 ∧
    right5.val (params i) = 0 ∧ right6.val (params i) = 0 := by
  have r : outputs = true := by
    rw [check,Bool.and_eq_true] at q; exact q.2
  simp only [outputs,Bool.and_eq_true] at r
  obtain ⟨⟨⟨m,n⟩,p⟩,s⟩ := r
  refine ⟨?_,?_,?_,?_⟩
  · have a := unweight (params i) (by decide : (4:ℤ) ≠ 0) m (by
      intro e
      rw [modelM,compare q t hx _ _ (by decide) e]
      change (γ:K)^6*coeff 6 i.M = 0
      rw [t.m,mul_zero])
    exact test_zero hx (by decide : 6 ≤ 12) (by decide +kernel) a.1 a.2
  · have a := unweight (params i) (by decide : (32:ℤ) ≠ 0) n (weigh _ (by
      intro e
      rw [modelN,compare q t hx _ _ (by decide) e]
      change (γ:K)^8*coeff 8 i.residual = 0
      rw [t.n.1,mul_zero]))
    exact test_zero hx (by decide : 8 ≤ 12) (by decide +kernel) a.1 a.2
  · have a := unweight (params i) (by decide : (4:ℤ) ≠ 0) p (weigh _ (by
      intro e
      rw [modelN,compare q t hx _ _ (by decide) e]
      change (γ:K)^10*coeff 10 i.residual = 0
      rw [t.n.2.1,mul_zero]))
    exact test_zero hx (by decide : 10 ≤ 12) (by decide +kernel) a.1 a.2
  obtain ⟨l,r,v⟩ := Value.equal_spec (params i) s
  rw [weigh _ (last_zero q t hx) l] at v
  exact test_zero hx (by decide : 12 ≤ 12) (by decide +kernel) r v.symm

end
end QS.RankTransverse.V.Fast.Angle.Right.Compute
