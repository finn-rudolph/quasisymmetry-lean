module

public import QS.Lib.ParticularPlaceM
import QS.Lib.CertSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination

/-! The lifting multipliers for the N row in the variable convention of
ParticularPlaceInputs. In the reduction under `PilotRegime` every Q₂ contribution
vanishes on P4. Exactly five C contributions (orders 0,1,2) and two M
contributions (orders 0,1) survive from the unrestricted corrections.
The C₄₃ input is left as a variable here. -/

@[expose] public section

namespace QS.PressurePlace.Lift

open PressureInput PressureRowModel Rows RowLift Cert

noncomputable section

def mChange := addP (addP q3Change (mulP mult_M_1 correction)) (mulP mult_M_2 corrD)

def corrDD := derivD 0 0 rates corrD
def mChangeD := derivD 0 0 rates mChange

/-- All the changes except the raw quartic input. The multiplier indices
are those of the certified Laurent identity in RowLiftRowN. -/
def changes : CPoly :=
  mulP mult_N_10 corrD ++ mulP mult_N_12 correction ++ mulP mult_N_15 corrDD ++
  mulP mult_N_24 mChangeD ++ mulP mult_N_25 mChange ++
  mulP mult_N_26 correction ++ mulP mult_N_27 corrD

def stepOk (p q : CPoly) : Bool :=
  checkDeriv 0 0 rates p q &&
    suppOk (([31, 32] ++ consts) ++ rates.map Prod.fst) nvars (orAll p)

theorem check_C : stepOk corrD corrDD = true := by decide +kernel
theorem check_M : stepOk mChange mChangeD = true := by decide +kernel

theorem products_ok :
    (noCarry (orAll mult_N_10) (orAll corrD) &&
     noCarry (orAll mult_N_12) (orAll correction) &&
     noCarry (orAll mult_N_15) (orAll corrDD) &&
     noCarry (orAll mult_N_24) (orAll mChangeD) &&
     noCarry (orAll mult_N_25) (orAll mChange) &&
     noCarry (orAll mult_N_26) (orAll correction) &&
     noCarry (orAll mult_N_27) (orAll corrD)) = true := by decide +kernel

theorem eval_changes {A : Type*} [CommRing A] (z : ℕ → A) :
    eval z changes =
      eval z mult_N_10 * eval z corrD + eval z mult_N_12 * eval z correction +
      eval z mult_N_15 * eval z corrDD + eval z mult_N_24 * eval z mChangeD +
      eval z mult_N_25 * eval z mChange + eval z mult_N_26 * eval z correction +
      eval z mult_N_27 * eval z corrD := by
  have hp := products_ok
  simp only [Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨h10, h12⟩, h15⟩, h24⟩, h25⟩, h26⟩, h27⟩
  simp only [changes, eval_append, eval_mulP _ _ _ h10, eval_mulP _ _ _ h12,
    eval_mulP _ _ _ h15, eval_mulP _ _ _ h24, eval_mulP _ _ _ h25,
    eval_mulP _ _ _ h26, eval_mulP _ _ _ h27]

variable {d : PressureData} {J : Set ℝ} {l : ℝ}

private theorem diff_change (hr : d.RegularOn J) (hR : d.RatesOn J) {p q : CPoly}
    (hc : stepOk p q = true) (hl : l ∈ J) : deriv (inputValue d p) l = inputValue d q l := by
  have hm := model_of_ratesOn hr hR
  have hs : ∀ j ∈ [31, 32] ++ consts, δ hr.isOpen (point d J j) = 0 := by
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      apply δ_point hr
      intro t
      rcases hj with rfl | rfl <;> simp [vars]
    exact hm.consts_ok j hj
  simp only [stepOk, Bool.and_eq_true] at hc
  obtain ⟨hd, hp⟩ := hc
  rw [← ev_eval_point hr q ⟨l, hl⟩,
    derivStep rates ([31, 32] ++ consts) nvars hd hp (point d J) (δ hr.isOpen)
      hm.rates_ok hs, ev_δ_of hr.isOpen (ev_eval_point hr p)]

private theorem diff_neg {f g : ℝ → ℝ} (ho : IsOpen J)
    (he : ∀ t ∈ J, f t = -g t) (hl : l ∈ J) : deriv f l = -deriv g l := by
  have hh : f =ᶠ[nhds l] -g := Filter.eventually_of_mem (ho.mem_nhds hl) he
  rw [hh.deriv_eq, deriv.neg]

theorem m_value (hr : d.RegularOn J) (h4 : Pressure.P4 d J) (hl : l ∈ J) :
    inputValue (auxData d) jet_M_0 l = -inputValue (auxData d) mChange l := by
  have he := m_input hr h4 hl
  unfold inputValue rowM at he
  rw [eval_append, eval_append, eval_append] at he
  unfold inputValue mChange
  rw [eval_addP, eval_addP]
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using he)

/-- The residual of the quartic input under `PilotRegime` after restoring every lower
row, pointwise along the arclength parameter. -/
theorem lifted (hr : d.RegularOn J) (h4 : Pressure.P4 d J) (hl : l ∈ J) :
    inputValue (auxData d) jet_N_0 l + inputValue (auxData d) changes l =
      inputValue (auxData d) jet_C43_0 l := by
  have hR := ratesOn_of_riccatiOn hr h4.1
  have hh := auxRegular hr
  have hR' := auxRates hR
  have hq : ∀ t ∈ J, inputValue (auxData d) jet_Q2_0 t = 0 := by
    intro t ht
    change eval (fun i => vars (auxData d) i t) jet_Q2_0 = 0
    rw [q_identity hr hR ht, (h4.2 t ht).1, mul_zero]
  have hq1 := deriv_zero hr.isOpen hq
  have hq2 := deriv_zero hr.isOpen hq1
  have hq3 := deriv_zero hr.isOpen hq2
  have hq4 := deriv_zero hr.isOpen hq3
  have hc : ∀ t ∈ J, inputValue (auxData d) jet_C_0 t = -inputValue (auxData d) correction t :=
    fun _ ht => eq_neg_of_add_eq_zero_left (Rows.reduced hr h4 ht).2
  have hc1 : ∀ t ∈ J, deriv (inputValue (auxData d) jet_C_0) t = -inputValue (auxData d) corrD t :=
    fun _ ht => (diff_neg hr.isOpen hc ht).trans (congrArg Neg.neg (corr_deriv hh hR' ht))
  have hc2 := (diff_neg hr.isOpen hc1 hl).trans (congrArg Neg.neg (diff_change hh hR' check_C hl))
  have hm : ∀ t ∈ J, inputValue (auxData d) jet_M_0 t = -inputValue (auxData d) mChange t :=
    fun _ ht => m_value hr h4 ht
  have hm1 := (diff_neg hr.isOpen hm hl).trans (congrArg Neg.neg (diff_change hh hR' check_M hl))
  have he := row_N_at hh hR' hl
  have h0 : inputValue (auxData d) mult_N_0 l = 1 := val_one
  have h28 : inputValue (auxData d) mult_N_28 l = -1 := eval_mult_N_28 _
  simp only [h0, h28, hq4 l hl, hq3 l hl, hq2 l hl, hq1 l hl, hq l hl, hc2, hc1 l hl, hc l hl,
    hm1, hm l hl, mul_zero, add_zero, one_mul] at he
  unfold inputValue at he ⊢
  rw [eval_changes]
  linear_combination -he

end

end QS.PressurePlace.Lift
