module

public import QS.Lib.ConicRecurrence
public import QS.Lib.QuarticRigidityProject
import QS.Lib.CertSum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! From the differential chart to the Laurent coefficients of P5.

A row p in K,η is multiplied by K¹⁰ to clear its negative powers. We
compare it with the terminal column in k,z by putting K = k², η = kz
and adding a multiple of k² + k⁻² + z² − 2A. Thus one kernel equality
checks the entire column, including the basis change. A vanishing row
has zero coefficients by independence on the conic arc. -/

@[expose] public section

namespace QS.Conic

open QS.Cert Quartic PressureInput

noncomputable section

/-- At the coefficient point slots 5 and 6 have been set to 1, so that
the powers of K and η in a selected term can simply be dropped. -/
def base (d : PressureData) (A w U V : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then A else if i = 1 then A⁻¹ else if i = 5 ∨ i = 6 then 1
  else vars d A w U V i 0

def point (d : PressureData) (A w U V l : ℝ) (i : ℕ) : ℝ :=
  if i = 5 then d.kSq l else if i = 6 then η d w l else base d A w U V i

/-- Slots 0,5,6 in the row mean A,K,η. In the chart they mean k,A,z. -/
def code (m : ℕ) : ℕ :=
  2 * digit m 5 + digit m 6 + digit m 2 * 256 ^ 2 + digit m 3 * 256 ^ 3 +
    digit m 4 * 256 ^ 4 + digit m 0 * 256 ^ 5 + digit m 6 * 256 ^ 6 + m / 256 ^ 7 * 256 ^ 7

def valid (m r : ℕ) : Bool := decide (
  m / 256 ^ 7 = r / 256 ^ 7 ∧ digit m 1 = 0 ∧ digit m 6 ≤ 1 ∧
  digit r 0 = 2 * digit m 5 + digit m 6 ∧ digit r 1 = 0 ∧
  digit r 2 = digit m 2 ∧ digit r 3 = digit m 3 ∧ digit r 4 = digit m 4 ∧
  digit r 5 = digit m 0 ∧ digit r 6 = digit m 6)

def recode (p : CPoly) : CPoly := p.map (fun t => (t.1, code t.2))

def face : CPoly :=
  [(1, 2), (1, 256 ^ 1 + 256 ^ 1), (-2, 256 ^ 5), (1, 256 ^ 6 + 256 ^ 6)]

/-- Check the row against column i at degree m. Scaling and shifting a
vanishing entry requires no cancellation. -/
def columnCheck (p q : CPoly) (c : ℤ) (iv m i : ℕ) (t : OTab) : Bool :=
  p.all (fun a => valid a.2 (code a.2)) &&
  noCarry (orAll face) (orAll q) &&
  finalCheck 64 64 (addP (recode p) (mulP face q)) c iv (m - 1 - i) i t

variable {d : PressureData} {J : Set ℝ} {s : Speed} {A w l₀ U V : ℝ}

private theorem high (d : PressureData) (A w U V l : ℝ) (i : ℕ) :
    point d A w U V l (7+i) = vars d A w U V (7+i) l := by
  simp only [point, base, vars, ite_eq_right (show 7+i ≠ 0 by omega),
    ite_eq_right (show 7+i ≠ 1 by omega), ite_eq_right (show 7+i ≠ 5 by omega),
    ite_eq_right (show 7+i ≠ 6 by omega), ite_eq_right (show ¬(7+i = 5 ∨ 7+i = 6) by omega)]

private theorem low (d : PressureData) (A w U V l : ℝ) {m r : ℕ} (hv : valid m r = true) :
    (∏ i ∈ Finset.range 7, point d A w U V l i ^ digit m i) =
    ∏ i ∈ Finset.range 7, vars d A w U V i l ^ digit r i := by
  simp only [valid, decide_eq_true_eq] at hv
  obtain ⟨_, h1, _, e0, e1, e2, e3, e4, e5, e6⟩ := hv
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, h1, e0, e1, e2, e3, e4, e5,
    e6, pow_zero, one_mul, mul_one]
  norm_num [point, base, vars, PressureData.kSq, eta_eq, pow_add, pow_mul, mul_pow]
  ring

private theorem mono_code (d : PressureData) (A w U V l : ℝ) {m r : ℕ} (hv : valid m r = true) :
    mono (point d A w U V l) m = mono (fun i => vars d A w U V i l) r := by
  rw [mono_eq_prod (point d A w U V l) (m := m) (N := 7 + (m+r)) (by omega),
    mono_eq_prod (fun i => vars d A w U V i l) (m := r) (N := 7 + (m+r)) (by omega),
    Finset.prod_range_add _ 7 (m+r), Finset.prod_range_add _ 7 (m+r), low d A w U V l hv]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [valid, decide_eq_true_eq] at hv
  rw [high]
  simp only [digit, pow_add, ← Nat.div_div_eq_div_mul, hv.1]

theorem eval_code (d : PressureData) (A w U V l : ℝ) (p : CPoly)
    (hv : p.all (fun a => valid a.2 (code a.2)) = true) :
    val (vars d A w U V) l (recode p) = eval (point d A w U V l) p := by
  unfold val recode
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    rw [List.map_cons, eval_cons, eval_cons, ih hv.2, mono_code _ _ _ _ _ _ hv.1]

theorem eval_face (h : Arc d J s A w l₀ U V) {l : ℝ} (hl : l ∈ J) :
    val (vars d A w U V) l face = 0 := by
  simp only [val, face, eval_cons, eval_nil,
    show 2 = (256 : ℕ) ^ 0 + 256 ^ 0 by decide,
    mono_add_unit _ (256 ^ 0) 0 (by decide), mono_add_unit _ (256 ^ 1) 1 (by decide),
    mono_add_unit _ (256 ^ 6) 6 (by decide), mono_unit]
  change (↑(1 : ℤ)) * (d.k l * d.k l) + (↑(1 : ℤ) * ((d.k l)⁻¹ * (d.k l)⁻¹) +
    (↑(-2 : ℤ) * A + (↑(1 : ℤ) * (z d w l * z d w l) + 0))) = 0
  push_cast
  linear_combination relation h hl

/-- A row available for coefficient extraction. -/
def Row (d : PressureData) (J : Set ℝ) (A w U V : ℝ) (p : CPoly) : Prop :=
  p.all (fun a => valid a.2 (code a.2)) = true ∧ ∀ l ∈ J, eval (point d A w U V l) p = 0

theorem column_zero (h : Arc d J s A w l₀ U V) {p q : CPoly} {c : ℤ} {iv m i : ℕ}
    {t : OTab} (hi : i < m)
    (ht : Rep (vars d A w U V) J m (Pressure.terminal d (Pressure.shape d m) m) t)
    (hc : columnCheck p q c iv m i t = true)
    (hz : ∀ l ∈ J, Pressure.C d m i l = 0) : Row d J A w U V p := by
  simp only [columnCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨hp, hq⟩, hc⟩ := hc
  refine ⟨hp, ?_⟩
  intro l hl
  have hg := (env h).guards l hl
  have he := finalCheck_sound ht hc (by omega) hl hg.1 hg.2
  change _ = _ * _ * Pressure.C d m i l at he
  rw [hz l hl, mul_zero, val_addP, eval_code _ _ _ _ _ _ _ hp] at he
  have hf := eval_face h hl
  unfold val at he hf
  rwa [eval_mulP _ _ _ hq, hf, zero_mul, add_zero] at he

theorem q_zero (h : Arc d J s A w l₀ U V) {m : ℕ} (hm : 2 ≤ m)
    (hz : ∀ l ∈ J, Pressure.Q d m l = 0) : ∀ l ∈ J, Pressure.C d m 0 l = 0 := by
  have he : (m : ℝ) ≠ 1 := by exact_mod_cast (show m ≠ 1 by omega)
  intro l hl
  exact (mul_eq_zero.mp (hz l hl)).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr he) h.regular.transverse)

end

end QS.Conic
