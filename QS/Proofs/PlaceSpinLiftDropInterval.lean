module

public import QS.Proofs.PlaceSpinLiftDropBase
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination

/-! All differential subtractions are made on the original open
interval, before taking Taylor germs. The oscillator zeros apply to
the lower rows too, including their derivatives. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Drop

open Cert Face Rows PressureInput PressureRowModel PressureQuartic Quartic

noncomputable section

variable {d : PressureData} {J : Set ℝ} {l : ℝ} {p : CPoly}

def Vanishes (x : ℕ → ℝ → ℝ) (J : Set ℝ) (p : CPoly) :=
  ∀ l ∈ J, val x l p = 0

theorem mode_zero (hp : d.ParticularThrough J 3) (hl : l ∈ J) (i : ℕ) (hi : i ∈ modes) :
    expanded d i l = 0 := by
  have h1 := hp 1 1 (by decide) (by unfold TransportPairs.slot; decide) l hl
  have h2 := hp 2 2 (by decide) (by unfold TransportPairs.slot; decide) l hl
  have h3 := hp 3 1 (by decide) (by unfold TransportPairs.slot; decide) l hl
  have h4 := hp 3 3 (by decide) (by unfold TransportPairs.slot; decide) l hl
  simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [h1.1,h1.2,h2.1,h2.2,h3.1,h4.1,h3.2,h4.2]

theorem val_trim (hp : d.ParticularThrough J 3) (hl : l ∈ J) (p : CPoly) :
    val (expanded d) l (trim p) = val (expanded d) l p := by
  unfold val trim
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [List.filter_cons,eval_cons]
    split
    · rw [eval_cons,ih]
    rename_i ha
    rw [List.all_eq_true] at ha
    push Not at ha
    obtain ⟨i,hi,hd⟩ := ha
    have hu : i < 48 := by
      exact of_decide_eq_true (List.all_eq_true.mp
        (show modes.all (fun i => decide (i < 48)) = true by decide) i hi)
    have hm : mono (fun j => expanded d j l) t.2 = 0 := by
      rw [mono_eq_prod _ (le_max_left t.2 48)]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (hu.trans_le (le_max_right t.2 48)))
      rw [mode_zero hp hl _ hi]
      apply zero_pow
      intro he
      simp [he] at hd
    rw [hm,mul_zero,zero_add,ih]

variable {x : ℕ → ℝ → ℝ}

theorem diff_zero (E : Env x J rates4 cs) (hc : canDiff p = true)
    (hp : Vanishes x J p) : Vanishes x J (next p) := by
  simp only [canDiff,Bool.and_eq_true] at hc
  have hh : eval (fun i => lift J (x i)) p = 0 := by
    refine ext_ev fun l => ?_
    rw [map_eval,map_zero]
    simp only [ev_lift (E.smooth _)]
    exact hp l l.2
  have he := RowLift.derivStep rates4 cs 48 (checkDeriv_self rates4 p hc.1) hc.2 _ _
    (rates_lift E.isOpen E.smooth fun c hc l hl => E.rates c hc l hl)
    (consts_lift E.isOpen E.smooth fun j hj l hl => E.consts j hj l hl)
  rw [hh,map_zero] at he
  intro l hl
  have ht := congrArg (ev (⟨l,hl⟩ : J)) he
  rw [map_eval,map_zero] at ht
  simp only [ev_lift (E.smooth _)] at ht
  rw [next,val_redP (E.guards l hl)]
  exact ht

theorem linear_zero (E : Env x J rates4 cs) {a : List CPoly}
    (hc : ready a p = true) (hp : Vanishes x J p) :
    Vanishes x J (linear a p) := by
  induction a generalizing p with
  | nil => intro l _; simp [linear,val]
  | cons c a ih =>
    simp only [ready,Bool.and_eq_true] at hc
    intro l hl
    have ht : val x l (linear a (next p)) = 0 := by
      cases a with
      | nil => simp [linear,val]
      | cons b a =>
        apply ih hc.2 _ l hl
        exact diff_zero E (by simpa using hc.1.2) hp
    rw [linear,val_addP,ht,add_zero]
    unfold val
    rw [eval_mulP _ _ _ hc.1.1,show eval (fun i => x i l) p = 0 from hp l hl,mul_zero]

theorem lower_zero (hr : d.RegularOn J) (hp : d.ParticularThrough J 3) (h4 : Pressure.P4 d J)
    (ok : (ready qs (trim rowQ) && ready cc (trim rowC) && ready ms (trim cleanM)) = true) :
    Vanishes (expanded d) J lowerRows := by
  have hR := ratesOn_of_riccatiOn hr h4.1
  have E := env hr hR
  simp only [Bool.and_eq_true] at ok
  have hq : Vanishes (expanded d) J (trim rowQ) := by
    intro l hl
    rw [val_trim hp hl,val_small d l (by decide +kernel)]
    change eval (fun i => vars (auxData d) i l) RowLift.jet_Q2_0 = 0
    rw [q_identity hr hR hl,(h4.2 l hl).1,mul_zero]
  have hc : Vanishes (expanded d) J (trim rowC) := by
    intro l hl
    rw [val_trim hp hl,val_small d l (by decide +kernel),rowC,val_append]
    exact (Rows.reduced hr h4 hl).2
  have hm : Vanishes (expanded d) J (trim cleanM) := by
    intro l hl
    rw [val_trim hp hl,val_small d l (by decide +kernel),val,clean_eval]
    exact m_input hr h4 hl
  intro l hl
  rw [lowerRows,val_addP,val_addP,linear_zero E ok.1.1 hq l hl,
    linear_zero E ok.1.2 hc l hl,linear_zero E ok.2 hm l hl,add_zero,add_zero]

theorem band_value (hr : d.RegularOn J) (hp : d.ParticularThrough J 3) (h4 : Pressure.P4 d J)
    (hz : Vanishes (expanded d) J lowerRows)
    (hl : l ∈ J) (h42 : val (expanded d) l row42 = 0) :
    val (expanded d) l residual = -2 * val (expanded d) l band := by
  rw [residual,val_redP ((env hr (ratesOn_of_riccatiOn hr h4.1)).guards l hl),
    val_append,val_append,val_trim hp hl,h42,val_negP,hz l hl,val_negP,val_shiftP]
  push_cast
  ring

end
end QS.PressurePlace.LiftJet.Spin.Drop
