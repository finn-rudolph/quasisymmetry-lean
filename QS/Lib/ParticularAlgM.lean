module

public import QS.Lib.ParticularAlgMCheck
import Mathlib.Analysis.Calculus.Deriv.Add
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Carry the shear corrections through the reduction of Q₃. At a tilt pole with finite components
this leaves the weight-four part unchanged. -/

@[expose] public section

namespace QS.ParticularAlg.Rows

open PressureInput PressureRowModel Cert RowLift Symbols Filter Topology

noncomputable section

variable {J : Set ℝ} {d : PressureData} {l : ℝ}

theorem correction_deriv (h : d.RegularOn J) (hR : d.RatesOn J) (hl : l ∈ J) :
    deriv (inputValue (auxData d) correction) l = inputValue (auxData d) dCorr l := by
  have E := (fullIns_ok h hR (n := 3) (by decide) le_rfl).env
  have he := RowLift.derivStep RowLift.rates ([31,32,33,34] ++ RowLift.consts) 64
    (checkDeriv_self _ correction (by decide +kernel)) (by decide +kernel)
    (point (auxData d) J) (δ E.isOpen)
    (rates_lift E.isOpen E.smooth fun c hc t ht => E.rates c hc t ht)
    (consts_lift E.isOpen E.smooth fun j hj t ht => E.consts j hj t ht)
  rw [← ev_eval_point (auxRegular h) dCorr ⟨l,hl⟩, dCorr, he, ev_δ_of E.isOpen
    (ev_eval_point (auxRegular h) correction)]

theorem reduced_M (h : d.RegularOn J) (hp : Pressure.P4 d J) (hl : l ∈ J) :
    inputValue (auxData d) Mrow l = 0 := by
  have hR := ratesOn_of_riccatiOn h hp.1
  have hh := auxRegular h
  have hr := auxRates hR
  have hq : ∀ t ∈ J, inputValue (auxData d) jet_Q2_0 t = 0 := by
    intro t ht
    rw [q_identity h hR ht, (hp.2 t ht).1, mul_zero]
  have hd := deriv_zero h.isOpen hq
  have he := row_M_at hh hr hl
  have h0 : inputValue (auxData d) mult_M_0 l = 1 := val_one (x := vars (auxData d)) (l := l)
  have h6 : inputValue (auxData d) mult_M_6 l = -1 := eval_mult_M_6 _
  rw [h0, hq l hl, hd l hl, deriv_zero h.isOpen hd l hl, h6] at he
  have hc : inputValue (auxData d) jet_C32_0 =ᶠ[𝓝 l] -inputValue (auxData d) correction := by
    filter_upwards [h.isOpen.mem_nhds hl] with t ht
    apply eq_neg_of_add_eq_zero_left
    rw [c_identity h hR ht, (hp.2 t ht).2.1, mul_zero]
  have hs := hc.deriv_eq
  rw [deriv.neg, correction_deriv h hR hl] at hs
  rw [hs, hc.eq_of_nhds, Pi.neg_apply] at he
  have hm := q3_identity h hR hl
  rw [(hp.2 l hl).2.2, mul_zero] at hm
  unfold inputValue Mrow
  rw [eval_addP, eval_addP, eval_addP, eval_mulP _ _ _ (by decide +kernel),
    eval_mulP _ _ _ (by decide +kernel)]
  unfold inputValue at he hm
  linear_combination hm - he

end

end QS.ParticularAlg.Rows
