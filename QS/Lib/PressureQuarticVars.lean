module

public import QS.Lib.PressureInputPilot
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! **The variables of degree 4.** The 39 variables (`QS.PressureRowModel.vars`) extended by
five functions of arclength that the row `C₄₃` needs:

| index | function of `l` | enters through |
|---|---|---|
| 39 | `B₄₀ = b 4 0` (constant) | the strength of degree 4 (the original list has `e31 … e04`, indices 31–34) |
| 40, 41 | `b₃₁ = d.modes.b 3 1`, `b₃₃ = d.modes.b 3 3` | the cubic transported modes in `radial` (cosines `a3`, `c3` are 23, 24) |
| 42, 43 | `P7 = D⁷ p_d`, `T7 = D⁷ Y_c` | the rates of `P6`, `T6` (11, 18), which the derivative of degree 4 meets |

`vars4 d i = vars d i` for `i < 39`; a certificate polynomial whose codes are below `256 ^ 39`
has the same value for both (`val_vars4`). The rate list `rates4` adds `D P6 = P7`,
`D T6 = T7` to `QS.RowLift.rates`, and `consts4` adds the constant profiles
`B₃₁ B₂₂ B₁₃ B₀₄ pp2 B₄₀` (31–34, 38, 39). `env4` proves the analytic environment (`Env`) on
`J` from `RegularOn J` and `RatesOn J` only. The cubic modes are not differentiated anywhere
(they enter `Pu`, `Pv` of degree 4 only), so they need no rate. -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureRowModel QS.PressureInput
open scoped ContDiff

noncomputable section

/-- The 44 variables of the quartic instance (table in the module docstring). -/
def vars4 (d : PressureData) : ℕ → ℝ → ℝ
  | 39 => fun _ => d.profiles.b 4 0
  | 40 => d.modes.b 3 1
  | 41 => d.modes.b 3 3
  | 42 => deriv^[7] d.pD
  | 43 => deriv^[7] d.Yc
  | i => vars d i

/-- The rate list of degree 4: the original rates and `D P6 = P7`, `D T6 = T7`, inserted in the
increasing order of the variables that `compsOk` requires (after `P5`, index 10, and after
`T5`, index 17). -/
def rates4 : List (ℕ × CPoly) :=
  QS.RowLift.rates.take 9 ++ [(11, var 42)] ++ (QS.RowLift.rates.drop 9).take 6 ++ [(18, var 43)] ++
    QS.RowLift.rates.drop 15

/-- The constants of degree 4: the original constants and `B₃₁ B₂₂ B₁₃ B₀₄ pp2 B₄₀`. -/
def consts4 : List ℕ := QS.RowLift.consts ++ [31, 32, 33, 34, 38, 39]

/-- All codes below `256 ^ 39` (only the 39 variables of `PressureRowModel`). -/
def small (P : CPoly) : Bool := P.all fun t => Nat.blt t.2 (256 ^ 39)

/-- The original rates and constants involve only the 39 variables of `PressureRowModel`. -/
def ratesSmall : Bool :=
  QS.RowLift.rates.all (fun c => Nat.blt c.1 39 && small c.2) && QS.RowLift.consts.all (fun j => Nat.blt j 39)

theorem ratesSmall_eq : ratesSmall = true := by decide +kernel

variable {d : PressureData} {J : Set ℝ}

theorem vars4_lt {i : ℕ} (hi : i < 39) : vars4 d i = vars d i := by
  unfold vars4
  split <;> first | omega | rfl

theorem digit_eq_zero_of_lt {m i : ℕ} (hm : m < 256 ^ 39) (hi : 39 ≤ i) : digit m i = 0 := by
  have : m < 256 ^ i := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hi)
  simp [digit, Nat.div_eq_of_lt this]

theorem mono_vars4 (l : ℝ) {m : ℕ} (hm : m < 256 ^ 39) :
    mono (fun k => vars4 d k l) m = mono (fun k => vars d k l) m := by
  unfold mono
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i < 39
  · dsimp only; rw [vars4_lt hi]
  · rw [digit_eq_zero_of_lt hm (by omega), pow_zero, pow_zero]

theorem val_vars4 (l : ℝ) {P : CPoly} (hP : small P = true) : val (vars4 d) l P = val (vars d) l P := by
  simp only [val, eval]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have h := List.all_eq_true.mp hP t ht
  rw [mono_vars4 l (Nat.blt_eq.mp h)]

theorem slot_three_one' : TransportPairs.slot 3 1 := ⟨le_rfl, by norm_num, rfl⟩
theorem slot_three_three' : TransportPairs.slot 3 3 := ⟨by norm_num, le_rfl, rfl⟩

theorem contDiffOn_vars4 (h : d.RegularOn J) (i : ℕ) : ContDiffOn ℝ ∞ (vars4 d i) J := by
  unfold vars4
  split
  · exact contDiffOn_const
  · exact (h.modes 3 1 (by norm_num) slot_three_one').2.1
  · exact (h.modes 3 3 (by norm_num) slot_three_three').2.1
  · exact contDiffOn_iterate_deriv h.isOpen (contDiffOn_pD h) 7
  · exact contDiffOn_iterate_deriv h.isOpen (contDiffOn_Yc h) 7
  · exact contDiffOn_vars h _

theorem mem_rates_small {c : ℕ × CPoly} (hc : c ∈ QS.RowLift.rates) : c.1 < 39 ∧ small c.2 = true := by
  have h := ratesSmall_eq
  unfold ratesSmall at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.1 c hc
  exact ⟨Nat.blt_eq.mp this.1, this.2⟩

theorem mem_consts_small {j : ℕ} (hj : j ∈ QS.RowLift.consts) : j < 39 := by
  have h := ratesSmall_eq
  unfold ratesSmall at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact Nat.blt_eq.mp (h.2 j hj)

/-- **The analytic environment of degree 4.** -/
theorem env4 (h : d.RegularOn J) (hR : d.RatesOn J) : Env (vars4 d) J rates4 consts4 where
  isOpen := h.isOpen
  smooth := contDiffOn_vars4 h
  rates := by
    intro c hc l hl
    have hP7 : deriv (vars4 d 11) l = val (vars4 d) l (var 42) := by
      rw [val_var]
      exact congrFun (Function.iterate_succ_apply' deriv 6 d.pD).symm l
    have hT7 : deriv (vars4 d 18) l = val (vars4 d) l (var 43) := by
      rw [val_var]
      exact congrFun (Function.iterate_succ_apply' deriv 6 d.Yc).symm l
    have hold : ∀ c ∈ QS.RowLift.rates, deriv (vars4 d c.1) l = val (vars4 d) l c.2 := fun c hc => by
      obtain ⟨h1, h2⟩ := mem_rates_small hc
      rw [val_vars4 l h2, vars4_lt h1]
      exact (rates_at h hR hl c hc).symm
    simp only [rates4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (((h1 | rfl) | h1) | rfl) | h1
    · exact hold c (List.mem_of_mem_take h1)
    · exact hP7
    · exact hold c (List.mem_of_mem_drop (List.mem_of_mem_take h1))
    · exact hT7
    · exact hold c (List.mem_of_mem_drop h1)
  consts := by
    intro j hj l hl
    rcases List.mem_append.mp hj with hj | hj
    · rw [vars4_lt (mem_consts_small hj)]
      exact consts_at h hR hl j hj
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact deriv_const l _
  guards := fun _ hl => guards_at h hl

/-- The degree-three environment (fewer rates and constants) for the extended variables. -/
theorem env4_pilot (h : d.RegularOn J) (hR : d.RatesOn J) :
    Env (vars4 d) J QS.RowLift.rates QS.RowLift.consts where
  isOpen := h.isOpen
  smooth := contDiffOn_vars4 h
  rates := fun c hc l hl => by
    obtain ⟨h1, h2⟩ := mem_rates_small hc
    rw [val_vars4 l h2, vars4_lt h1]
    exact (rates_at h hR hl c hc).symm
  consts := fun j hj l hl => (env4 h hR).consts j (List.mem_append_left _ hj) l hl
  guards := fun _ hl => guards_at h hl

/-! ### Degree-three inputs for the extended variables -/

theorem pilotP_ok4 (hP : PilotRegime d) : PInsOk (vars4 d) J d pilotP where
  b := by
    intro i j h2 h3 l _
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> first | omega |
      simp [pilotP, pilotB, val_var, vars4, vars, val_nil', hP.2.2]
  n := fun l _ => by simp [pilotP, val_var, vars4, vars]
  ni := fun l _ => by simp [pilotP, val_var, vars4, vars]
  jn := fun l _ => by simp [pilotP, val_nil', hP.1]
  I₂ := fun l _ => by simp [pilotP, val_var, vars4, vars]
  I₄ := fun l _ => by simp [pilotP, val_var, vars4, vars]
  j₂ := fun l _ => by simp [pilotP, val_nil', hP.1]
  j₄ := fun l _ => by simp [pilotP, val_nil', hP.2.1]
  pp := fun l _ => by simp [pilotP, val_var, vars4, vars]
  pp2 := fun l _ => by simp [pilotP, val_var, vars4, vars]
  a := fun j h1 h2 _ _ => by
    interval_cases j <;> simp [pilotP, val_var, vars4, vars]
  bm := fun j h1 h2 _ _ => by
    interval_cases j <;> simp [pilotP, val_var, vars4, vars]

theorem q_k {m : ℕ} : Rep (vars4 d) J m (Pressure.axial d.k) (cO (var 0)) :=
  rep_axial fun l _ => by rw [val_var, Nat.cast_one, one_mul]; rfl

theorem q_ki {m : ℕ} : Rep (vars4 d) J m (Pressure.axial fun l => (d.k l)⁻¹) (cO (var 1)) :=
  rep_axial fun l _ => by rw [val_var, Nat.cast_one, one_mul]; rfl

theorem q_k2i {m : ℕ} : Rep (vars4 d) J m (Pressure.axial fun l => 1 / (2 * d.k l)) (cstO 2 (var 1)) :=
  rep_axial fun l _ => by
    rw [val_var]
    show (2 : ℝ) * (1 / (2 * d.k l)) = (d.k l)⁻¹
    rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

theorem q_tau (h : d.RegularOn J) {m : ℕ} : Rep (vars4 d) J m (Pressure.axial d.τ) (cO pilotTau) :=
  rep_axial fun l hl => by
    rw [val_tau, Nat.cast_one, one_mul]
    simp only [vars4, vars]
    have hk : d.k l ≠ 0 := k_ne h hl
    simp only [PressureData.Yc, PressureData.kSq]
    field_simp
    ring

theorem q_sigma (h : d.RegularOn J) {m : ℕ} : Rep (vars4 d) J m (Pressure.axial d.σ) (cO pilotSigma) :=
  rep_axial fun l _ => by
    rw [val_sigma, Nat.cast_one, one_mul]
    simp only [vars4, vars]
    have hn := h.transverse
    simp only [PressureData.x]
    field_simp

theorem q_nk : ∀ l ∈ J, (d.profiles.n)⁻¹ * (d.k l)⁻¹ = val (vars4 d) l pilotNK := fun l _ => by
  rw [val_nk]; rfl

/-- The extended variables give the same degree-three input tables, so the existing checks apply. -/
theorem pilotIns_ok4 (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) {n : ℕ} (h1 : 1 ≤ n)
    (h3 : n ≤ 3) : InsOk (vars4 d) J d n (pilotIns n) := by
  have hPo := pilotP_ok4 (J := J) hP
  refine ⟨h1, env4_pilot h hR, fun _ => q_k, fun _ => q_tau h, fun _ => q_sigma h,
    fun _ => q_ki, fun _ => q_k2i, q_nk, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [pilotIns]
  · exact rep_density hPo h3
  · exact rep_longitudinal hPo h3
  · exact rep_radial hPo (by omega)
  · exact rep_angular hPo (by omega)
  · exact rep_speed hPo (by unfold B; omega)

theorem guards4 (h : d.RegularOn J) {l : ℝ} (hl : l ∈ J) :
    vars4 d 0 l * vars4 d 1 l = 1 ∧ vars4 d 2 l * vars4 d 3 l = 1 :=
  guards_at h hl

end

end QS.PressureQuartic
