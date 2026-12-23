module

public import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.NormNum

/-! Reduction rules for x, p⁽ⁱ⁾ and Y⁽ⁱ⁾. -/

public section

namespace QS.ClockCurve.Tilt

open Pressure ActiveClock Packed Cert RowLift LaurentSeries TaylorField

theorem unary {R : Type*} [CommRing R] (x : ℕ → R) (p : Packed) (a : ℤ) (i : ℕ)
    (h : Gives x p (a*x i)) : Rule.Holds ⟨a,[i],p⟩ x := by
  simpa only [Rule.Holds,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]

theorem binary {R : Type*} [CommRing R] (x : ℕ → R) (p : Packed) (i l : ℕ)
    (h : Gives x p (x i*x l)) : Rule.Holds ⟨1,[i,l],p⟩ x := by
  simpa only [Rule.Holds,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one, Int.cast_one,one_mul]

variable {j : ℂ} (u : Curve)

theorem rp_ok (j : ℂ) (i : ℕ) (hi : i ≤ 4) : (rp i).Holds (env u j) := by
  apply unary _ (advance^[i] p₀) 1 (5+i)
  rw [Int.cast_one,one_mul,env,ite_eq_left (by omega : 5+i < 39),jet_p _ _ i (by omega),
    ← taylor_iter]
  exact advance_ok (p_val u j) _

theorem ry_ok (hj : j^2 = -1) (i : ℕ) (hi : i ≤ 4) : (ry i).Holds (env u j) := by
  apply unary _ (advance^[i] y₀) 2 (12+i)
  rw [Int.cast_ofNat,env,ite_eq_left (by omega : 12+i < 39),jet_Y _ _ i (by omega),
    ← taylor_iter,← twos]
  exact advance_ok (y_val u hj) _

theorem rules_ok (hj : j^2 = -1) : ∀ r ∈ rules, r.Holds (env u j) := by
  have hx : rx.Holds (env u j) := by
    apply unary _ x₀ 1 4
    rw [Int.cast_one,one_mul]
    exact x_val u j
  have hJ : rj.Holds (env u j) := by
    apply binary _ (const (-1)) 39 39
    change Gives (env u j) _ (c j*c j)
    rw [← pow_two,← map_pow,hj,map_neg,map_one]
    simpa using num (env u j) (-1)
  have hK : rk.Holds (env u j) := by
    have h₁ : env u j 1 = u.k⁻¹ := jet_k_inv u.hr u.hs
    apply binary _ (const 1) 0 1
    rw [show env u j 0 = u.k from rfl,h₁,mul_inv_cancel₀ u.nk]
    simpa using num (env u j) 1
  have hN : rn.Holds (env u j) := by
    have h₂ : env u j 2 = c u.n := taylor_const _ _
    have h₃ : env u j 3 = (c u.n)⁻¹ := jet_n_inv u.d u.s
    apply binary _ (const 1) 2 3
    rw [h₂,h₃,mul_inv_cancel₀ u.cn]
    simpa using num (env u j) 1
  simp only [rules, clean, List.cons_append, List.nil_append, List.forall_mem_cons,
    hx,hJ,hK,hN,true_and,
    rp_ok u j 0 (by decide), rp_ok u j 1 (by decide), rp_ok u j 2 (by decide),
    rp_ok u j 3 (by decide), rp_ok u j 4 (by decide), ry_ok u hj 0 (by decide),
    ry_ok u hj 1 (by decide), ry_ok u hj 2 (by decide), ry_ok u hj 3 (by decide),
    ry_ok u hj 4 (by decide)]
  simp

end QS.ClockCurve.Tilt
