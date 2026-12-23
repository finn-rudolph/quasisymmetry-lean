module

public import QS.Lib.QuarticExampleChart
import QS.Lib.PressureRowModelVars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The differential chart is valid before imposing any pressure rows.
The examples can therefore use it to prove P5, including when a pair
is added by replacing the sources before the first shape step. -/

public section

namespace QS.QuarticExample.Lower

open QS.Cert PressureInput PressureQuartic Quartic Quartic.Tables Quartic.Ellipse
open scoped ContDiff

/-- Hypotheses for computing the rows. Only pairs of degrees at most
three enter, so the two quartic pairs are entirely free. -/
structure Given (d : PressureData) (J : Set ℝ) (a A w l₀ : ℝ) : Prop where
  regular : d.RegularOn J
  particular : d.ParticularThrough J 3
  conic : d.HasConicOn J a A w l₀

variable {d : PressureData} {J : Set ℝ} {A w l₀ : ℝ}

section Chart

variable {a : ℝ}

/- The three moving variables of the differential chart are k, 1/k and
z = -k'/w. Derive their rates using the oscillator in (K-A, kz). This
avoids dividing by k' at a turn. -/

theorem relation (h : Given d J a A w l₀) {l : ℝ} (hl : l ∈ J) :
    z d w l ^ 2 + d.k l ^ 2 + (d.k l)⁻¹ ^ 2 = 2 * A := by
  have hs := (orbit h.regular h.conic).sq hl
  rw [eta_eq, mul_pow, PressureData.kSq] at hs
  have hk := (h.regular.positive l hl).ne'
  field_simp
  linear_combination hs

private theorem z_smooth (h : Given d J a A w l₀) : ContDiffOn ℝ ∞ (z d w) J :=
  (PressureRowModel.contDiffOn_iterate_deriv h.regular.isOpen h.regular.curvature 1).neg.div_const w

private theorem dz (h : Given d J a A w l₀) {l : ℝ} (hl : l ∈ J) :
    deriv (z d w) l = w * (d.k l - (d.k l)⁻¹ ^ 3) := by
  have hk := ((h.regular.curvature.differentiableOn (by simp)) l hl).differentiableAt
    (h.regular.isOpen.mem_nhds hl)
  have hz := (((z_smooth h).differentiableOn (by simp)) l hl).differentiableAt
    (h.regular.isOpen.mem_nhds hl)
  have he := ((orbit h.regular h.conic).spin l hl).2
  rw [show η d w = fun l => d.k l * z d w l from funext (eta_eq d w)] at he
  have hder := (hk.hasDerivAt.mul hz.hasDerivAt).unique he
  rw [dk d h.conic.2.2.1, ξ, PressureData.kSq] at hder
  have hp := (h.regular.positive l hl).ne'
  apply mul_left_cancel₀ hp
  calc
    _ = 2 * w * (d.k l ^ 2 - A) + w * z d w l ^ 2 := by linear_combination hder
    _ = d.k l * (w * (d.k l ^ 2 - (d.k l)⁻¹ ^ 2) / d.k l) := by
      rw [mul_div_cancel₀ _ hp]
      linear_combination w * relation h hl
    _ = _ := by field_simp

theorem env (h : Given d J a A w l₀) : Env (vars d A w) J rates consts where
  isOpen := h.regular.isOpen
  smooth := by
    intro i
    by_cases hi : i = 0
    · subst i; exact h.regular.curvature
    by_cases hj : i = 1
    · subst i; exact h.regular.curvature.inv fun l hl => (h.regular.positive l hl).ne'
    by_cases hz : i = 6
    · subst i; exact z_smooth h
    unfold vars
    simp only [hi, hj, hz, ite_false]
    exact contDiffOn_const
  rates := by
    intro c hc l hl
    have h0 : vars d A w 0 l = d.k l := rfl
    have h1 : vars d A w 1 l = (d.k l)⁻¹ := rfl
    have h2 : vars d A w 2 l = w := rfl
    have h6 : vars d A w 6 l = z d w l := rfl
    simp only [rates, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · simp only [val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 2) 6 (by decide),
        mono_unit, h2, h6, Int.cast_neg, Int.cast_one, neg_one_mul, add_zero]
      exact dk d h.conic.2.2.1 l
    · simp only [val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 1 + 256 ^ 1 + 256 ^ 2) 6 (by decide),
        mono_add_unit _ (256 ^ 1 + 256 ^ 1) 2 (by decide), mono_add_unit _ (256 ^ 1) 1 (by decide),
        mono_unit, h1, h2, h6, Int.cast_one, one_mul, add_zero]
      have hk := ((h.regular.curvature.differentiableOn (by simp)) l hl).differentiableAt
        (h.regular.isOpen.mem_nhds hl)
      change deriv (d.k)⁻¹ l = _
      rw [(hk.hasDerivAt.inv (h.regular.positive l hl).ne').deriv, dk d h.conic.2.2.1]
      simp only [div_eq_mul_inv, ← inv_pow]
      ring
    · simp only [val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 0) 2 (by decide),
        mono_add_unit _ (256 ^ 1 + 256 ^ 1 + 256 ^ 1) 2 (by decide),
        mono_add_unit _ (256 ^ 1 + 256 ^ 1) 1 (by decide), mono_add_unit _ (256 ^ 1) 1 (by decide),
        mono_unit, h0, h1, h2, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul, add_zero]
      change deriv (z d w) l = _
      rw [dz h hl]
      ring
  consts := by
    intro i hi l hl
    simp only [consts, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hi
    have hle : 2 ≤ i ∧ i ≠ 6 := by
      rcases hi with (rfl | rfl | rfl | rfl) | ⟨j, _, rfl⟩ <;> omega
    unfold vars
    simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, hle.2, ite_false]
    exact deriv_const _ _
  guards := fun l hl => ⟨mul_inv_cancel₀ (h.regular.positive l hl).ne', mul_inv_cancel₀ h.conic.2.2.1⟩

private theorem rep_sig (h : Given d J a A w l₀) (m : ℕ) :
    Rep (vars d A w) J m (Pressure.axial d.σ) (cO sig) := by
  apply rep_axial
  intro l hl
  simp only [val, sig, eval_cons, eval_nil, mono_add_unit _ (256 ^ 1) 6 (by decide), mono_unit,
    Nat.cast_one, Int.cast_neg, Int.cast_one, neg_one_mul, one_mul, add_zero]
  change d.σ l = -((d.k l)⁻¹ * z d w l)
  rw [(h.conic.2.2.2.2 l hl).2.1, z]
  ring

private theorem rep_tau {b : ℕ} (h : Given d J b A w l₀) (m : ℕ) :
    Rep (vars d A w) J m (Pressure.axial d.τ) (tau b) := by
  have hb : b = 1 ∨ b = 2 := by exact_mod_cast h.conic.1
  have ht (l : ℝ) (hl : l ∈ J) := (h.conic.2.2.2.2 l hl).2.2
  rcases hb with rfl | rfl
  all_goals
    simp only [tau, cO]
    apply rep_axial
    intro l hl
    have h0 : vars d A w 0 l = d.k l := rfl
    have h1 : vars d A w 1 l = (d.k l)⁻¹ := rfl
    have h2 : vars d A w 2 l = w := rfl
    have h6 : vars d A w 6 l = z d w l := rfl
    have h12 : vars d A w 12 l = d.profiles.I₂ := rfl
  · simp only [val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 1 + 256 ^ 1) 2 (by decide),
      mono_add_unit _ (256 ^ 1) 1 (by decide), mono_unit, h1, h2, h12,
      ht l hl, PressureData.kSq, div_eq_mul_inv, ← inv_pow]
    push_cast
    ring
  · simp only [val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 1 + 256 ^ 1) 2 (by decide),
      mono_add_unit _ (256 ^ 1) 1 (by decide), mono_add_unit _ (256 ^ 0 + 256 ^ 0) 2 (by decide),
      mono_add_unit _ (256 ^ 0) 0 (by decide), mono_add_unit _ (256 ^ 2 + 256 ^ 6) 6 (by decide),
      mono_add_unit _ (256 ^ 2) 6 (by decide), mono_unit, h0, h1, h2, h6, h12,
      ht l hl, PressureData.kSq, div_eq_mul_inv, ← inv_pow]
    push_cast
    linear_combination w * relation h hl

end Chart

variable {a n : ℕ}

private theorem data_ok (h : Given d J a A w l₀) : QInsOk (vars d A w) J d (data a) := by
  have h0 (j m : ℕ) (hj : j ≤ 3) (hs : TransportPairs.slot j m) (l : ℝ) (hl : l ∈ J) :
      d.modes.a j m l = val (vars d A w) l [] ∧ d.modes.b j m l = val (vars d A w) l [] := by
    simpa only [val, eval_nil] using h.particular j m hj hs l hl
  refine ⟨⟨fun i j _ hi l _ => b_value d A w i j (by omega) l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun j h1 h2 l hl => (h0 j j (by omega) ⟨h1, le_rfl, rfl⟩ l hl).1,
    fun j h1 h2 l hl => (h0 j j (by omega) ⟨h1, le_rfl, rfl⟩ l hl).2⟩,
    fun i j he l _ => b_value d A w i j (by omega) l, ?_,
    fun l hl => (h0 3 1 le_rfl (by unfold TransportPairs.slot; decide) l hl).1,
    fun l hl => (h0 3 1 le_rfl (by unfold TransportPairs.slot; decide) l hl).2,
    fun l hl => (h0 3 3 le_rfl (by unfold TransportPairs.slot; decide) l hl).1,
    fun l hl => (h0 3 3 le_rfl (by unfold TransportPairs.slot; decide) l hl).2⟩
  all_goals intro l _
  · simp only [data, val, eval_cons, eval_nil, mono_unit, Int.cast_natCast, add_zero]
    exact h.conic.2.2.2.1
  all_goals try (simp only [data, profiles, val_atom]; rfl)
  simp only [data, val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 12) 14 (by decide), mono_unit]
  change _ = ((↑(2 : ℤ)) * (d.profiles.I₂ * d.profiles.j₂) + (↑(-1 : ℤ) * d.profiles.pp2 + 0))
  push_cast
  ring

private theorem rep_prefactor (h : Given d J a A w l₀) (hm : n ≤ B) :
    Rep (vars d A w) J n
      (Pressure.scalar (d.profiles.n⁻¹) - Pressure.scalar (d.profiles.j₂ / d.profiles.n ^ 2) * Pressure.q)
      (prefactor n a) := by
  have hn := h.conic.2.2.2.1
  have hw := h.conic.2.2.1
  have ha : (a : ℝ) ≠ 0 := left_ne_zero_of_mul (hn ▸ h.regular.transverse)
  refine rep_sub (rep_axial fun l _ => ?_) (rep_mul (rep_axial fun l _ => ?_) (rep_q hm))
  · rw [val_atom, hn]
    change _ = w⁻¹
    field_simp
  · simp only [val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 3 + 256 ^ 3) 14 (by decide),
      mono_add_unit _ (256 ^ 3) 3 (by decide), mono_unit, Int.cast_one, one_mul, add_zero]
    change _ = w⁻¹ * w⁻¹ * d.profiles.j₂
    rw [hn]
    push_cast
    field_simp

private theorem radial_table (h : Given d J a A w l₀) :
    Rep (vars d A w) J 3 (Pressure.radial d) (radial a) := by
  have q := data_ok h
  exact rep_add (rep_through_low (rep_mul (rep_prefactor h (by decide)) (rep_angInv3 (rep_f3 q)))
    (by decide)) (rep_sum_Icc _ (trans4O (data a)) 1 3 fun _ _ => rep_trans4 q _ (by omega))

/-- The two conics share the sources of the first six rows. This and the
pivot and row lemmas also apply at a = 2 for the other witness of `ParticularConics`. -/
theorem input_ok (h : Given d J a A w l₀) (h1 : 1 ≤ n) (hn : n ≤ 4) :
    InsOk (vars d A w) J d n (input a n) := by
  have hq := data_ok h
  refine ⟨h1, env h, ?_, rep_tau h, rep_sig h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    exact rep_axial fun l hl => by rw [val_atom, Nat.cast_one, one_mul]; rfl
  · intro m
    exact rep_axial fun l hl => by rw [val_atom, Nat.cast_one, one_mul]; rfl
  · intro m
    apply rep_axial
    intro l _
    rw [val_atom]
    change (↑(2 : ℕ) : ℝ) * (1 / (2 * d.k l)) = (d.k l)⁻¹
    push_cast
    rw [one_div, mul_inv]
    ring
  · intro l _
    simp only [input, val, eval_cons, eval_nil, add_zero, Int.cast_one, one_mul]
    rw [mono_add_unit _ _ 4 (by decide), mono_unit, mul_comm]
    rfl
  all_goals dsimp only [input]
  · exact rep_density4 hq hn
  · exact rep_longitudinal4 hq hn
  · exact (radial_table h).mono (by omega)
  · exact rep_angular hq.P (by omega)
  · exact rep_speed hq.P (by unfold B; omega)

end QS.QuarticExample.Lower
