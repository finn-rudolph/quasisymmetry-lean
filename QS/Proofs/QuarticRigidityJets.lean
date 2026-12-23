module

public import QS.Lib.QuarticRigidityTables
public import QS.Proofs.QuarticRigidityFixedK
import QS.Lib.PressureRowModelVars
import QS.Lib.CertUnit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The constant-curvature jet model. -/

@[expose] public section

namespace QS.Quartic.Tables

open QS.Cert PressureInput PressureRowModel
open scoped ContDiff

noncomputable section

def jets (d : PressureData) (i : ℕ) : ℝ → ℝ :=
  if i = 6 then d.x else deriv^[if i ≤ 5 then i - 4 else i - 5] d.Yc

def fixedTau : CPoly :=
  [(-1, 256 ^ 1 + 256 ^ 1 + 256 ^ 2), (1, 256 ^ 4), (1, 256 ^ 12)]

def fixedSigma : CPoly := [(-1, 256 ^ 3 + 256 ^ 6)]

def fixedRate : CPoly :=
  [(1, 256 ^ 2 + 256 ^ 2),
   (-1, 256 ^ 1 + 256 ^ 1 + 256 ^ 1 + 256 ^ 1 + 256 ^ 2 + 256 ^ 2),
   (2, 256 ^ 1 + 256 ^ 1 + 256 ^ 2 + 256 ^ 4),
   (1, 256 ^ 6 + 256 ^ 6)]

def jetRates : List (ℕ × CPoly) :=
  [(4, atom 5), (5, atom 7), (6, fixedRate), (7, atom 8),
    (8, atom 9), (9, atom 10), (10, atom 11)]

def fixedConstants : List ℕ := [0, 1, 2, 3] ++ (List.range 52).map (12 + ·)

def jetIns (n : ℕ) := ins n fixedTau fixedSigma jetRates fixedConstants

variable {d : PressureData} {J : Set ℝ} {k : ℝ}

theorem fixed_tau_val (l : ℝ) :
    d.τ l = val (coords d (jets d)) l fixedTau := by
  simp only [fixedTau, val, eval_cons, eval_nil, mono_unit,
    mono_add_unit _ (256 ^ 1 + 256 ^ 1) 2 (by decide),
    mono_add_unit _ (256 ^ 1) 1 (by decide)]
  change d.τ l = ((-1 : ℤ) : ℝ) * ((d.k l)⁻¹ * (d.k l)⁻¹ * d.profiles.n) +
    ((↑(1 : ℤ) : ℝ) * d.Yc l + ((↑(1 : ℤ) : ℝ) * d.profiles.I₂ + 0))
  rw [PressureData.Yc, PressureData.kSq, div_eq_mul_inv, ← inv_pow, sq]
  push_cast
  ring

theorem fixed_sigma_val {z : ℕ → ℝ → ℝ} (h : d.RegularOn J) (hz : z 6 = d.x) (l : ℝ) :
    d.σ l = val (coords d z) l fixedSigma := by
  simp only [fixedSigma, val, eval_cons, eval_nil,
    mono_add_unit _ (256 ^ 3) 6 (by decide), mono_unit]
  change d.σ l = ((-1 : ℤ) : ℝ) * (d.profiles.n⁻¹ * z 6 l) + 0
  rw [hz, PressureData.x]
  have := h.transverse
  push_cast
  field_simp
  ring

theorem fixed_rate_val (h : FixedK d J k) (l : ℝ) (hl : l ∈ J) :
    deriv d.x l = val (coords d (jets d)) l fixedRate := by
  rw [((ratesOn_of_riccatiOn h.regular h.rows.1.1) l hl).2]
  simp only [fixedRate, val, eval_cons, eval_nil,
    mono_add_unit _ (256 ^ 6) 6 (by decide),
    mono_add_unit _ (256 ^ 2) 2 (by decide),
    mono_add_unit _ (256 ^ 1 + 256 ^ 1 + 256 ^ 2) 4 (by decide),
    mono_add_unit _ (256 ^ 1 + 256 ^ 1) 2 (by decide),
    mono_add_unit _ (256 ^ 1 + 256 ^ 1 + 256 ^ 1 + 256 ^ 1 + 256 ^ 2) 2 (by decide),
    mono_add_unit _ (256 ^ 1 + 256 ^ 1 + 256 ^ 1 + 256 ^ 1) 2 (by decide),
    mono_add_unit _ (256 ^ 1 + 256 ^ 1 + 256 ^ 1) 1 (by decide),
    mono_add_unit _ (256 ^ 1 + 256 ^ 1) 1 (by decide),
    mono_add_unit _ (256 ^ 1) 1 (by decide), mono_unit]
  have hk : coords d (jets d) 1 l = (d.k l)⁻¹ := rfl
  have hn : coords d (jets d) 2 l = d.profiles.n := rfl
  have ht : coords d (jets d) 4 l = d.Yc l := rfl
  have hx : coords d (jets d) 6 l = d.x l := rfl
  rw [hk, hn, ht, hx]
  simp only [PressureData.kSq, div_eq_mul_inv, ← inv_pow]
  push_cast
  ring

theorem fixed_consts (h : FixedK d J k) (z : ℕ → ℝ → ℝ) (i : ℕ) (hi : i ∈ fixedConstants) :
    ∀ l ∈ J, deriv (coords d z i) l = 0 := by
  simp only [fixedConstants, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at hi
  intro l hl
  rcases hi with (rfl | rfl | rfl | rfl) | ⟨j, _, rfl⟩
  · exact deriv_of_eqOn h.regular.isOpen h.const hl
  · apply deriv_of_eqOn (c := k⁻¹) h.regular.isOpen _ hl
    intro t ht
    change (d.k t)⁻¹ = _
    rw [h.const t ht]
  · exact deriv_const l d.profiles.n
  · exact deriv_const l d.profiles.n⁻¹
  · have he : coords d z (12 + j) = fun _ => value d.profiles (12 + j) := by
      funext t
      unfold coords
      split_ifs <;> first | rfl | omega
    rw [he]
    exact deriv_const _ _

theorem coord_smooth (h : d.RegularOn J) {z : ℕ → ℝ → ℝ} (hz : ∀ i, ContDiffOn ℝ ∞ (z i) J)
    (i : ℕ) : ContDiffOn ℝ ∞ (coords d z i) J := by
  by_cases h0 : i = 0
  · subst i; exact h.curvature
  by_cases h1 : i = 1
  · subst i; exact h.curvature.inv fun l hl => (h.positive l hl).ne'
  by_cases hi : 4 ≤ i ∧ i < 12
  · unfold coords
    simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left hi]
    exact hz i
  · unfold coords
    simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_right hi]
    exact contDiffOn_const

theorem jet_env (h : FixedK d J k) : Env (coords d (jets d)) J jetRates fixedConstants where
  isOpen := h.regular.isOpen
  smooth := coord_smooth h.regular (by
    intro i
    unfold jets
    split_ifs
    · exact contDiffOn_x h.regular
    · exact contDiffOn_iterate_deriv h.regular.isOpen (contDiffOn_Yc h.regular) _
    · exact contDiffOn_iterate_deriv h.regular.isOpen (contDiffOn_Yc h.regular) _)
  rates := by
    intro c hc l hl
    simp only [jetRates, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact fixed_rate_val h l hl | (simp only [val_atom]; rfl)
  consts := fixed_consts h _
  guards := guards h.regular

theorem jet_ins_ok (h : FixedK d J k) {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 4) :
    InsOk (coords d (jets d)) J d n (jetIns n) :=
  ins_ok (fun j m hj => h.particular j m (by omega)) (jet_env h)
    (fun l _ => fixed_tau_val l) (fun l _ => fixed_sigma_val h.regular rfl l) h1 hn

end

end QS.Quartic.Tables
