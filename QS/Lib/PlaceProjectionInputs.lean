module

public import QS.Lib.PlaceProjectionTables
import QS.Lib.CertSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The 48 variables of the unrestricted jet. Adapted from
PressureQuarticVars and PressureQuarticPilot. The first 39 variables
agree with the model used in ParticularPlaceQThree. This lets that
proof supply the entire cubic shape unchanged. -/

@[expose] public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureRowModel PressureQuartic Cert Rows
open scoped ContDiff

noncomputable section

def expanded (d : PressureData) : ℕ → ℝ → ℝ
  | 39 => fun _ => d.profiles.b 4 0
  | 44 => fun _ => d.profiles.b 3 1
  | 45 => fun _ => d.profiles.b 2 2
  | 46 => fun _ => d.profiles.b 1 3
  | 47 => fun _ => d.profiles.b 0 4
  | i => vars4 (auxData d) i

variable {d : PressureData} {J : Set ℝ}

theorem expanded_lt {i : ℕ} (hi : i < 39) : expanded d i = vars (auxData d) i := by
  unfold expanded
  split <;> first | omega | exact vars4_lt hi

theorem smooth (h : d.RegularOn J) (i : ℕ) : ContDiffOn ℝ ∞ (expanded d i) J := by
  unfold expanded
  split <;> first | exact contDiffOn_const | exact contDiffOn_vars4 (auxRegular h) i

theorem val_small (d : PressureData) (l : ℝ) {P : CPoly} (hp : small P = true) :
    val (expanded d) l P = val (vars (auxData d)) l P := by
  simp only [val, eval]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have h := Nat.blt_eq.mp (List.all_eq_true.mp hp t ht)
  congr 1
  unfold mono
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i < 39
  · dsimp only; rw [expanded_lt hi]
  · rw [digit_eq_zero_of_lt h (by omega), pow_zero, pow_zero]

def cubicTable : OTab → Bool
  | none => false
  | some (_, T) => T.all fun e => small e.2

attribute [local semireducible] Rep in
theorem rep_expand {n : ℕ} {f : Pressure.Poly} {t : OTab}
    (h : Rep (vars (auxData d)) J n f t) (ht : cubicTable t = true) :
    Rep (expanded d) J n f t := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  intro l hl
  have he : tpoly (expanded d) l T = tpoly (vars (auxData d)) l T := by
    unfold tpoly
    congr 1
    refine List.map_congr_left fun e he => ?_
    rw [val_small d l (List.all_eq_true.mp ht e he)]
  rw [he]
  exact h l hl

theorem env (h : d.RegularOn J) (hR : d.RatesOn J) :
    Env (expanded d) J rates4 (consts4 ++ [44, 45, 46, 47]) where
  isOpen := h.isOpen
  smooth := smooth h
  rates := by
    intro c hc l hl
    have hold : ∀ c ∈ RowLift.rates, deriv (expanded d c.1) l = val (expanded d) l c.2 := by
      intro c hc
      obtain ⟨h1, h2⟩ := mem_rates_small hc
      rw [val_small d l h2, expanded_lt h1]
      exact (rates_at (auxRegular h) (auxRates hR) hl c hc).symm
    simp only [rates4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (((h1 | rfl) | h1) | rfl) | h1
    · exact hold c (List.mem_of_mem_take h1)
    · rw [val_var]
      exact congrFun (Function.iterate_succ_apply' deriv 6 d.pD).symm l
    · exact hold c (List.mem_of_mem_drop (List.mem_of_mem_take h1))
    · rw [val_var]
      exact congrFun (Function.iterate_succ_apply' deriv 6 d.Yc).symm l
    · exact hold c (List.mem_of_mem_drop h1)
  consts := by
    intro j hj l hl
    simp only [consts4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (hj | hj) | hj
    · rw [expanded_lt (mem_consts_small hj)]
      exact consts_at (auxRegular h) (auxRates hR) hl j hj
    · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact deriv_const l _
    · rcases hj with rfl | rfl | rfl | rfl <;> exact deriv_const l _
  guards := fun _ hl => guards_at h hl

theorem params_ok : PInsOk (expanded d) J d params where
  b := by
    intro i j h2 h3 l _
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> first | omega |
      simp [params, fullP, pilotB, val_var, expanded, vars4, vars, auxData]
  n := fun l _ => (val_var (expanded d) l 2).symm
  ni := fun l _ => (val_var (expanded d) l 3).symm
  jn := fun l _ => (val_var (expanded d) l 34).symm
  I₂ := fun l _ => (val_var (expanded d) l 35).symm
  I₄ := fun l _ => (val_var (expanded d) l 36).symm
  j₂ := fun l _ => (val_var (expanded d) l 32).symm
  j₄ := fun l _ => (val_var (expanded d) l 33).symm
  pp := fun l _ => (val_var (expanded d) l 37).symm
  pp2 := fun l _ => (val_var (expanded d) l 38).symm
  a := fun j h1 h2 _ _ => by
    interval_cases j <;> simp [params, fullP, pilotP, val_var, expanded, vars4, vars, auxData]
  bm := fun j h1 h2 _ _ => by
    interval_cases j <;> simp [params, fullP, pilotP, val_var, expanded, vars4, vars, auxData]

private theorem val_prod (x : ℕ → ℝ → ℝ) (l : ℝ) :
    val x l (mulP (var 32) (var 35)) = x 32 l * x 35 l := by
  have h : noCarry (orAll (var 32)) (orAll (var 35)) = true := by decide +kernel
  unfold val
  rw [eval_mulP _ _ _ h]
  exact congrArg₂ (· * ·) (val_var x l 32) (val_var x l 35)

theorem profiles_ok : QInsOk (expanded d) J d profiles where
  P := params_ok
  b4 := by
    intro i j h l _
    have hi : i ≤ 4 := by omega
    obtain rfl : j = 4 - i := by omega
    interval_cases i <;> simp [profiles, params, val_var, expanded]
  c4 := by
    intro l _
    simp only [profiles, val_addP, val_negP, val_shiftP, val_prod, val_var]
    push_cast
    rw [← mul_assoc, ← sub_eq_add_neg]
    rfl
  a31 := fun l _ => (val_var (expanded d) l 23).symm
  b31 := fun l _ => (val_var (expanded d) l 40).symm
  a33 := fun l _ => (val_var (expanded d) l 24).symm
  b33 := fun l _ => (val_var (expanded d) l 41).symm

theorem inputs_ok (h : d.RegularOn J) (hR : d.RatesOn J) : InsOk (expanded d) J d 4 inputs := by
  have hQ := profiles_ok (d := d) (J := J)
  refine ⟨by decide, env h hR, ?_, ?_, ?_, ?_, ?_, ?_, rep_density4 hQ le_rfl,
    rep_longitudinal4 hQ le_rfl, rep_radial4 hQ, rep_angular hQ.P le_rfl, rep_speed hQ.P (by decide)⟩
  · exact fun _ => rep_expand (pilot_k (d := auxData d)) (by decide)
  · exact fun _ => rep_expand (pilot_tau (auxRegular h)) (by decide)
  · exact fun _ => rep_expand (pilot_sigma (auxRegular h)) (by decide)
  · exact fun _ => rep_expand (pilot_ki (d := auxData d)) (by decide)
  · exact fun _ => rep_expand (pilot_k2i (d := auxData d)) (by decide)
  · exact fun l _ => (val_nk (expanded d) l).symm

end

end QS.PressurePlace.Quartic
