module

public import QS.Proofs.AlgFastBranchHorizon
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two signed families of normalized derivatives. The factors
1±t stay outside the recurrences, even where one of them vanishes. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.NRow

open LaurentSeries

noncomputable section

/-- After extracting pⁱ(p±jT), iterate δ + (a∓b) + iλ. -/
def jet {A : Type} [CommRing A] (D : A → A) (L r : A) : ℕ → A
  | 0 => 1
  | i+1 => D (jet D L r i) + (r+i*L)*jet D L r i

variable {w : Polar} {u : Signed w} (f : u.Regular)

def R (i : ℕ) := jet f.δ u.rate₀ (u.a₀-u.b₀) i
def Q (i : ℕ) := jet f.δ u.rate₀ (u.a₀+u.b₀) i

private theorem next (u : Signed w) (i : ℕ) (z : Germ) :
    w.c^(i+2) * derivative ℂ z = w.D (w.c^(i+1) * z) +
      (i+1:Germ)*(u.rate₀.val)*(w.c^(i+1) * z) := by
  have he : w.D w.c = -u.rate₀.val*w.c := by
    change w.D w.c = -(w.a-u.b*u.t)*w.c
    rw [u.rate,w.dc u.hp]
  rw [w.D.leibniz,w.D.leibniz_pow,he,w.apply z,Nat.add_sub_cancel,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,Nat.cast_succ]
  ring

private theorem normalized (z : Germ) (A r : u.horizon)
    (hz : w.c*z = A.val) (hA : f.δ A = (r-u.rate₀)*A) (i : ℕ) :
    w.c^(i+1) * ((derivative ℂ)^[i] z) = (A * jet f.δ u.rate₀ r i).val := by
  induction i with
  | zero => rw [jet,mul_one,Function.iterate_zero_apply,pow_one,hz]
  | succ i ih =>
    rw [Function.iterate_succ_apply',next u i,ih,← f.val,f.δ.leibniz,hA,jet]
    simp only [smul_eq_mul,Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_sub,
      show (i : u.horizon).val = (i : Germ) from map_natCast u.horizon.val i]
    ring

private theorem spin (w : Polar) (j : ℂ) (i : ℕ) :
    (derivative ℂ)^[i] (w.p + algebraMap ℂ Germ j*w.T) =
      (derivative ℂ)^[i] w.p + algebraMap ℂ Germ j*((derivative ℂ)^[i] w.T) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,map_add,TaylorField.derivative_mul,
      LaurentSeries.algebraMap_apply,TaylorField.derivative_C,zero_mul,zero_add,
      Function.iterate_succ_apply',Function.iterate_succ_apply']

theorem plus_jet (i : ℕ) :
    w.c^(i+1) * ((derivative ℂ)^[i] w.p + u.J*((derivative ℂ)^[i] w.T)) =
      (1+u.t)*(R f i).val := by
  have h : f.δ (1+u.t₀) = (u.a₀-u.b₀-u.rate₀)*(1+u.t₀) := by
    rw [map_add,f.δ.map_one_eq_zero,f.dt,rate₀]; ring
  have hz : w.c*(w.p+u.J*w.T) = (1+u.t₀).val := by
    change w.c*(w.p+u.J*w.T) = 1+u.J*(w.T*w.c)
    rw [mul_add,w.cp u.hp]; ring
  rw [J,← spin]
  exact normalized f _ _ _ hz h i

theorem minus_jet (i : ℕ) :
    w.c^(i+1) * ((derivative ℂ)^[i] w.p - u.J*((derivative ℂ)^[i] w.T)) =
      (1-u.t)*(Q f i).val := by
  have h : f.δ (1-u.t₀) = (u.a₀+u.b₀-u.rate₀)*(1-u.t₀) := by
    rw [sub_diff,f.δ.map_one_eq_zero,f.dt,rate₀]; ring
  have hz : w.c*(w.p+algebraMap ℂ Germ (-u.j)*w.T) = (1-u.t₀).val := by
    change w.c*(w.p+algebraMap ℂ Germ (-u.j)*w.T) = 1-u.J*(w.T*w.c)
    rw [map_neg,mul_add,w.cp u.hp,J]; ring
  rw [← show (derivative ℂ)^[i] (w.p + algebraMap ℂ Germ (-u.j)*w.T) =
      (derivative ℂ)^[i] w.p - u.J*((derivative ℂ)^[i] w.T) by
        rw [spin,map_neg,J]; ring]
  exact normalized f _ _ _ hz h i

end

end QS.ParticularAlg.Fast.Branch.Signed.NRow
