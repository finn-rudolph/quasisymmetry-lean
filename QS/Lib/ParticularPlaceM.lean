module

public import QS.Lib.ParticularPlaceQThree
public import QS.Lib.ParticularPlaceModel
import QS.Lib.CertSum
import QS.Lib.RowLiftStepsQ2
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The reduced M row for unrestricted profiles. The change in the
cubic input contributes once directly and once differentiated. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open Cert PressureInput RowLift PressureRowModel

noncomputable section

def corrD := derivD 0 0 rates correction

def rowM : CPoly :=
  jet_M_0 ++ q3Change ++ mulP mult_M_1 correction ++ mulP mult_M_2 corrD

theorem corr_check : checkDeriv 0 0 rates correction corrD = true := by decide +kernel

theorem corr_supp :
    suppOk (([31, 32] ++ consts) ++ rates.map Prod.fst) nvars (orAll correction) = true := by
  decide +kernel

theorem corr_prod : noCarry (orAll mult_M_1) (orAll correction) = true := by decide +kernel
theorem corrD_prod : noCarry (orAll mult_M_2) (orAll corrD) = true := by decide +kernel

variable {d : PressureData} {U : Set ℝ} {s : ℝ}

theorem corr_deriv (hr : d.RegularOn U) (hR : d.RatesOn U) (hs : s ∈ U) :
    deriv (inputValue d correction) s = inputValue d corrD s := by
  have hm := model_of_ratesOn hr hR
  have hc : ∀ j ∈ [31, 32] ++ consts, δ hr.isOpen (point d U j) = 0 := by
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      apply δ_point hr
      intro l
      rcases hj with rfl | rfl <;> simp [vars]
    exact hm.consts_ok j hj
  rw [← ev_eval_point hr corrD ⟨s, hs⟩,
    derivStep rates ([31, 32] ++ consts) nvars corr_check corr_supp (point d U) (δ hr.isOpen)
      hm.rates_ok hc, ev_δ_of hr.isOpen (ev_eval_point hr correction)]

theorem m_input (hr : d.RegularOn U) (h4 : Pressure.P4 d U) (hs : s ∈ U) :
    inputValue (auxData d) rowM s = 0 := by
  have hR := ratesOn_of_riccatiOn hr h4.1
  have hh := auxRegular hr
  have hR' := auxRates hR
  have hq : ∀ t ∈ U, inputValue (auxData d) jet_Q2_0 t = 0 := by
    intro t ht
    change eval (fun i => vars (auxData d) i t) jet_Q2_0 = 0
    rw [q_identity hr hR ht, (h4.2 t ht).1, mul_zero]
  have hc : ∀ t ∈ U, inputValue (auxData d) jet_C32_0 t = -inputValue (auxData d) correction t := by
    intro t ht
    exact eq_neg_of_add_eq_zero_left (by rw [c_identity hr hR ht, (h4.2 t ht).2.1, mul_zero])
  have hd := deriv_zero hr.isOpen hq
  have hd' : deriv (inputValue (auxData d) jet_C32_0) s =
      -inputValue (auxData d) corrD s := by
    have he : inputValue (auxData d) jet_C32_0 =ᶠ[nhds s] -(inputValue (auxData d) correction) :=
      Filter.eventually_of_mem (hr.isOpen.mem_nhds hs) hc
    rw [he.deriv_eq, deriv.neg, corr_deriv hh hR' hs]
  have he := row_M_at hh hR' hs
  have h0 : inputValue (auxData d) mult_M_0 s = 1 := val_one
  have h6 : inputValue (auxData d) mult_M_6 s = -1 := eval_mult_M_6 _
  rw [h0, h6, hq s hs, hd s hs, deriv_zero hr.isOpen hd s hs, hc s hs, hd'] at he
  have h3 := q3_identity hr hR hs
  rw [(h4.2 s hs).2.2, mul_zero] at h3
  unfold inputValue rowM
  rw [eval_append, eval_append, eval_append, eval_mulP _ _ _ corr_prod, eval_mulP _ _ _ corrD_prod]
  unfold inputValue at h3 he
  linear_combination h3 - he

theorem m_germ (hr : d.RegularOn U) (hs : s ∈ U)
    (hp : d.ParticularThrough U 3) (h4 : Pressure.P4 d U)
    (h : Curve (d.germField s) (d.coord s 0)) :
    eval (jet h (d.germX s) (d.coord s 2) (d.coord s 3) (constants d s)) rowM = 0 :=
  jet_zero hr hs hp h (fun _ ht => m_input hr h4 ht)

end

end QS.PressurePlace.Rows
