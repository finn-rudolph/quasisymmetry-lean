module

public import QS.Lib.IndependentClockExclusionProxy
public import QS.Lib.ParticularPlaceSignPoly
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Signed chart for a steep speed. Unlike the particular-solution
specialization, insert a sign slot before slot 19 and shift every
oscillator and profile by one. No input is zeroed. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open ActiveClock LaurentSeries TaylorField MomentField Cert PressurePlace PressurePlace.Face

noncomputable section

def signed (i : ℕ) := if i < 19 then signedVar i else Formula.x (i+1)
def changeSign (p : CPoly) :=
  sumAll ((substitute signed 39 p).poly.map fun t => [lower 8 t])
def changeOk (p : CPoly) :=
  p.all (fun e => decide (e.2 < 256^39)) && (substitute signed 39 p).safe

def component (u : Site) (j : ℂ) := u.p-c j*u.Y

def signedJets (u : Site) (j : ℂ) (i : ℕ) :=
  if i < 12 then u.jets i else if i < 19 then
    (derivative ℂ)^[i-12] (component u j)
  else if i = 19 then c j else u.jets (i-1)

variable {j : ℂ} {u : Site} {a b : ℚ} {hot : Bool} {p : CPoly}

theorem component_jet (u : Site) (j : ℂ) (m : ℕ) :
    (derivative ℂ)^[m] (component u j) =
      (derivative ℂ)^[m] u.p-c j*(derivative ℂ)^[m] u.Y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply',ih,map_sub,derivative_mul,
      show derivative ℂ (c j) = 0 from derivative_C j,zero_mul,zero_add]

theorem signed_val (u : Site) (hj : j^2 = -1) (i : ℕ) :
    (signed i).val (signedJets u j) = u.jets i := by
  by_cases hi : i < 12
  · simp [signed,signedVar,hi,show i < 19 by omega,Formula.val,signedJets]
  by_cases hl : i < 19
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    simp only [signed,signedVar,ite_eq_left hl,ite_eq_right hi,Formula.val,signedJets,
      show ¬ 19 < 12 by decide,show ¬ 19 < 19 by decide,ite_true,ite_false,
      Nat.add_sub_cancel_left,show 12+m-7 = 5+m by omega,ite_eq_left (show 5+m < 12 by omega)]
    rw [component_jet,Site.jets,jet_p _ _ m (by omega),jet_Y _ _ m (by omega),
      iter,iter]
    have hs : c j ^ 2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
    change c j * (_ + _ * (derivative ℂ)^[m] u.p) = (derivative ℂ)^[m] u.Y
    push_cast
    linear_combination -((derivative ℂ)^[m] u.Y)*hs
  simp [signed,hl,Formula.val,signedJets,show ¬i+1 < 12 by omega,show ¬i+1 < 19 by omega,
    show i+1 ≠ 19 by omega]

theorem change_eval (hc : changeOk p = true) (hj : j^2 = -1) :
    eval (signedJets u j) (changeSign p) = eval u.jets p := by
  rw [changeOk,Bool.and_eq_true] at hc
  have hs : signedJets u j 19 ^ 2 = -1 := by
    change c j ^ 2 = -1
    rw [← map_pow,hj,map_neg,map_one]
  rw [changeSign,lower_sum _ hs,Formula.eval_poly _ hc.2,val_substitute _ _ hc.1,
    funext (signed_val u hj)]

theorem change_zero (hc : changeOk p = true) (hj : j^2 = -1) (hz : eval u.jets p = 0) :
    eval (signedJets u j) (changeSign p) = 0 := (change_eval hc hj).trans hz

def signedEnv (u : Site) (a b : ℚ) (j : ℂ) (i : ℕ) :=
  if i < 12 then environment u a b i else signedJets u j i

theorem signed_lead (h : u.Ordinary a) (hx : u.Lead u.x (value u a hot) a)
    (hy : OrdGe u.o (component u j) (-b)) (i : ℕ) :
    u.Lead (signedJets u j i) ((proxy hot i).val (signedEnv u a b j)) (Weight.cost a b i) := by
  by_cases he : i < 12
  · have hl := proxy_val h hx h.spin i
    have hw : Weight.cost a b i = Weight.cost a (max 1 a) i := by
      simp [Weight.cost,Weight.spin,show ¬12 ≤ i by omega]
    have hh : (proxy hot i).val (signedEnv u a b j) =
        (proxy hot i).val (environment u a (max 1 a)) := by
      by_cases ht : i = 4
      · subst i
        cases hot <;> rfl
      by_cases hr : 5 ≤ i
      · simp only [proxy,model,ite_eq_right ht,ite_eq_left (And.intro hr he),
          Formula.val,factor_val]
        cases hot <;> rfl
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl|rfl|rfl|rfl <;> rfl
    rw [hh,hw,signedJets,ite_eq_left he]
    exact hl
  by_cases ht : i < 19
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    have hw : Weight.cost a b (12+m) = b+m*a := by
      unfold Weight.cost Weight.curvature Weight.rate Weight.spin
      split_ifs <;> first | omega | (push_cast; ring)
    have hm : component u j ∈ u.E := sub_mem u.pm (mul_mem (C_mem _ _) u.ym)
    rw [hw,signedJets,ite_eq_right he,ite_eq_left ht,Nat.add_sub_cancel_left]
    simp only [proxy,model,ite_eq_right (show ¬12+m=4 by omega),
      ite_eq_right (show ¬ (5 ≤ 12+m ∧ 12+m < 12) by omega),
      ite_eq_left (show 12 ≤ 12+m ∧ 12+m < 19 by omega),Nat.add_sub_cancel_left,
      Formula.val,factor_val]
    exact h.jets (Site.Lead.refl hy) hm m
  have hw : Weight.cost a b i = 0 := by
    unfold Weight.cost Weight.curvature Weight.rate Weight.spin
    split_ifs <;> first | omega | simp
  have hp : proxy hot i = Formula.x i := by unfold proxy model; split_ifs <;> first | omega | rfl
  rw [hp,Formula.val,signedEnv,ite_eq_right he,hw]
  apply Site.Lead.refl
  rw [neg_zero,signedJets,ite_eq_right he,ite_eq_right ht]
  apply u.bounded
  split
  · exact C_mem _ _
  exact u.extra _ (by omega)

end
end QS.ClockExclusion.Edge
