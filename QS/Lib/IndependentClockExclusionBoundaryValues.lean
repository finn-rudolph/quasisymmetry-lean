module

public import QS.Lib.IndependentClockExclusionBoundary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! Explicit normalized equations, before solving the profile. -/

public section

namespace QS.ClockExclusion.Edge.Boundary

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert MomentField

variable {u : Site} {a : ℚ} {j : ℂ}

theorem cold_q (h : Boundary u a j false) : Higher u.o (8*zone u j + 1) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have ht := h.row edge_cold_q Q_ok u.data.four_rows.1.q
  apply h.drop 2 (mul_mem (ofNat_mem _ 2) (u.rational a))
    (mul_ne_zero two_ne (by exact_mod_cast h.pole.positive.ne'))
  simp only [limitColdQ,prod,k2,p2,alpha,power,Formula.val] at ht
  simp only [show signedEnv u a (2-a) j 0 = u.k from rfl,
    show signedEnv u a (2-a) j 4 = (a:Ser) from rfl,
    show signedEnv u a (2-a) j 5 = u.P from rfl,
    show signedEnv u a (2-a) j 12 = component u j from rfl] at ht
  convert ht using 1
  · unfold zone
    push_cast
    field_simp [u.kn]
  push_cast
  ring

theorem cold_c (h : Boundary u a j false) :
    Higher u.o ((8*(a:Ser)^3+32*(a:Ser)^2-24*(a:Ser)-32)*zone u j +
      ((a:Ser)^2-5*(a:Ser)-4)) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have ht := h.row edge_cold_c C_ok u.data.four_rows.1.c
  apply h.drop 3 (mul_mem (ofNat_mem _ 12) (C_mem _ j)) (mul_ne_zero (by norm_num) h.nz)
  simp only [limitColdC,prod,sum,k2,alpha,power,Formula.val] at ht
  simp only [show signedEnv u a (2-a) j 0 = u.k from rfl,
    show signedEnv u a (2-a) j 4 = (a:Ser) from rfl,
    show signedEnv u a (2-a) j 5 = u.P from rfl,
    show signedEnv u a (2-a) j 12 = component u j from rfl,
    show signedEnv u a (2-a) j 19 = c j from rfl] at ht
  convert ht using 1
  · unfold zone c
    push_cast
    field_simp [u.kn]
    ring
  push_cast
  ring

theorem hot_q (h : Boundary u a j true) :
    Higher u.o ((a:Ser)*c u.d₀-4*(a:Ser)-4-8*((a:Ser)+4)*((a:Ser)+1)*zone u j) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have ht := h.row edge_hot_q Q_ok u.data.four_rows.1.q
  apply h.drop 2 (u.rational a) (by exact_mod_cast h.pole.positive.ne')
  simp only [limitHotQ,prod,sum,k2,p2,alpha,plusOne,signedG,power,Formula.val,d_val] at ht
  simp only [show signedEnv u a (2-a) j 0 = u.k from rfl,
    show signedEnv u a (2-a) j 4 = (a:Ser) from rfl,
    show signedEnv u a (2-a) j 5 = u.P from rfl,
    show signedEnv u a (2-a) j 12 = component u j from rfl] at ht
  convert ht using 1
  · unfold zone
    push_cast
    field_simp [u.kn]
    ring
  push_cast
  ring

theorem hot_c (h : Boundary u a j true) :
    Higher u.o ((152*(a:Ser)^3+216*(a:Ser)^2-64)*zone u j -
      3*c u.d₀*(a:Ser)^2+7*(a:Ser)^2-4*(a:Ser)-8) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have ht := h.row edge_hot_c C_ok u.data.four_rows.1.c
  have hn : (a:Ser)+1 ≠ 0 := by exact_mod_cast (show a+1 ≠ 0 by linarith [h.steep])
  apply h.drop 3 (mul_mem (mul_mem (ofNat_mem _ 6) (C_mem _ j)) (add_mem (u.rational a) (one_mem _)))
    (mul_ne_zero (mul_ne_zero (by norm_num) h.nz) hn)
  simp only [limitHotC,prod,sum,k2,alpha,plusOne,power,Formula.val,d_val] at ht
  simp only [show signedEnv u a (2-a) j 0 = u.k from rfl,
    show signedEnv u a (2-a) j 4 = (a:Ser) from rfl,
    show signedEnv u a (2-a) j 5 = u.P from rfl,
    show signedEnv u a (2-a) j 12 = component u j from rfl,
    show signedEnv u a (2-a) j 19 = c j from rfl] at ht
  convert ht using 1
  · unfold zone c
    push_cast
    field_simp [u.kn]
    ring
  push_cast
  ring

end QS.ClockExclusion.Edge.Boundary
