module

public import QS.Proofs.ClockQuadraticExampleGeometry
public import QS.Proofs.ClockQuadraticExampleSound
import QS.Proofs.QuarticExampleInputs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! Identification of the moving inputs. The pre-P5 chart supplies
the geometric slots on the same conic without pairs. Rebuild the sources
with the actual quadratic pair before the first shape step. -/

namespace QS.ClockQuadraticExample

open Cert PressureInput PressureQuartic Quartic Quartic.Tables Quartic.Ellipse
open QuarticExample.Lower (Given)
open QuarticExample (Scaled represents_read poly_eval)

noncomputable section

private def x (t : ℝ) := vars (base t) (A t) t

private theorem strength_ok (t : ℝ) (i j : ℕ) (hj : j ≤ 4) (l : ℝ) :
    (forced t).profiles.b i j = val (x t) l (sources.P.b i j) := by
  by_cases he : j % 2 = 0
  · simp only [sources, he, ite_true]
    exact b_value (a := 1) (base t) (A t) t i j (by omega) l
  · simp only [sources, he, ite_false, val_nil]
    change QuarticExample.read (strengthAt i j) t = 0
    have hg : strengthAt i j = ⟨1, []⟩ := by unfold strengthAt; split <;> first | rfl | omega
    rw [hg, QuarticExample.read, QuarticExample.polynomial, zero_div]

private theorem pair_ok (t : ℝ) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 2) (l : ℝ) :
    (forced t).modes.a j j l = val (x t) l (sources.P.a j) ∧
    (forced t).modes.b j j l = val (x t) l (sources.P.bm j) := by
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · simp [forced, sources, val_nil]
  have h0 : x t 0 l = (base t).k l := rfl
  have h5 : x t 5 l = A t := rfl
  have h6 : x t 6 l = z (base t) t l := rfl
  have h7 : x t 7 l = V t := rfl
  simp only [forced, and_self, ite_true, sources, val, eval_cons, eval_nil, eta_eq, ξ,
    PressureData.kSq, mono_add_unit _ (256^0 + 256^6) 7 (by decide),
    mono_add_unit _ (256^0 + 256^0) 7 (by decide), mono_add_unit _ (256^5) 7 (by decide),
    mono_add_unit _ (256^0) 6 (by decide), mono_add_unit _ (256^0) 0 (by decide),
    mono_unit, h0, h5, h6, h7]
  push_cast
  constructor <;> ring

private theorem sources_ok (t : ℝ) : QInsOk (x t) Set.univ (forced t) sources := by
  have item (i : ℕ) (l : ℝ) (_ : l ∈ Set.univ) := (val_atom (x t) l i).symm
  have empty (l : ℝ) (_ : l ∈ Set.univ) := (val_nil (x := x t) (l := l)).symm
  refine ⟨⟨fun i j _ h l _ => strength_ok t i j (by omega) l,
    item 2, item 3, ?_, item 12, item 13, empty, empty, empty, item 17,
    fun j h1 h2 l _ => (pair_ok t j h1 h2 l).1, fun j h1 h2 l _ => (pair_ok t j h1 h2 l).2⟩,
    fun i j h l _ => strength_ok t i j (by omega) l, ?_, empty, empty, empty, empty⟩
  all_goals intro l _
  · change 0 / t ^ 2 = val (x t) l []
    rw [val_nil, zero_div]
  · simp only [sources, val, eval_cons, eval_nil, mono_unit]
    change 2 * 0 * (profile t).I₂ - (profile t).pp2 = (↑(-1 : ℤ)) * (profile t).pp2 + 0
    push_cast
    ring

private theorem inputs_ok {t : ℝ} (p : Parameters t) : InsOk (x t) Set.univ (forced t) 4 inputs := by
  have h : Given (base t) Set.univ (↑(1 : ℕ)) (A t) t 0 := by
    rw [Nat.cast_one]
    exact ⟨p.regular, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩, p.form⟩
  have hi := QuarticExample.Lower.input_ok h (n := 4) (by decide) le_rfl
  have hq := sources_ok t
  refine ⟨hi.pos, hi.env, hi.k, hi.τ, hi.σ, hi.ki, hi.k2i, ?_,
    rep_density4 hq le_rfl, rep_longitudinal4 hq le_rfl, rep_radial4 hq,
    rep_angular hq.P le_rfl, rep_speed hq.P (by decide)⟩
  intro l _
  simp only [inputs, val, eval_cons, eval_nil, mono_add_unit _ (256^1) 3 (by decide),
    mono_unit, Int.cast_one, one_mul, add_zero]
  exact mul_comm _ _

private theorem energy_ok {t : ℝ} (p : Parameters t) (l : ℝ) :
    x t 6 l ^ 2 = val (x t) l energy := by
  have hs := p.path.sq (Set.mem_univ l)
  rw [eta_eq, mul_pow, PressureData.kSq] at hs
  have hk := (p.regular.positive l (Set.mem_univ _)).ne'
  simp only [energy, val, eval_cons, eval_nil, mono_add_unit _ (256^0) 0 (by decide),
    mono_add_unit _ (256^1) 1 (by decide), mono_unit]
  change z (base t) t l ^ 2 =
    (↑(-1 : ℤ)) * ((base t).k l * (base t).k l) +
    (↑(-1 : ℤ) * (((base t).k l)⁻¹ * ((base t).k l)⁻¹) + (↑(2 : ℤ) * A t + 0))
  push_cast
  field_simp
  linear_combination hs

private def y (t l : ℝ) (i : ℕ) :=
  if i = 0 then t else if i = 10 then x t 0 l else x t i l

private theorem unchanged (t l : ℝ) (i : ℕ) (h : i ≠ 0) (h' : i ≠ 10) :
    Scaled.Represents (y t l) ⟨1, atom i⟩ (x t i l) := by
  simp [Scaled.Represents, atom, mono_unit, y, h, h']

private theorem strength_read (v : ℕ → ℝ) (i j : ℕ) :
    (strengthAt i j).Represents v (QuarticExample.read (strengthAt i j) (v 0)) := by
  apply represents_read
  all_goals unfold strengthAt; split <;> decide

private theorem preliminary (t l : ℝ) (i : ℕ) :
    (assign i).Represents (y t l)
      (if i = 3 then QuarticExample.read Input.invn t else x t i l) := by
  by_cases hi : i < 20
  · interval_cases i
    · change Scaled.Represents (y t l) ⟨1, atom 10⟩ (x t 0 l)
      simp only [Scaled.Represents, atom, eval_cons, eval_nil, mono_unit, Nat.cast_one,
        Int.cast_one, one_mul, add_zero]
      rfl
    all_goals try exact unchanged t l _ (by decide) (by decide)
    · change Scaled.Represents (y t l) Input.freq t
      simp [Scaled.Represents, Input.freq, show mono (y t l) 1 = t from mono_unit (y t l) 0]
    · exact represents_read (y t l) (p := Input.invn) (by decide) (by decide)
    · exact represents_read (y t l) (p := Input.amp) (by decide) (by decide)
    · exact represents_read (y t l) (p := Input.V) (by decide) (by decide)
    · change Scaled.Represents (y t l) ⟨1, []⟩ 0
      simp [Scaled.Represents]
    · exact represents_read (y t l) (p := Input.current) (by decide) (by decide)
    · exact represents_read (y t l) (p := Input.I4) (by decide) (by decide)
    · exact represents_read (y t l) (p := Input.pp2) (by decide) (by decide)
  · simp only [assign, hi, ite_false, show i ≠ 3 by omega, x, vars, show i ≠ 0 by omega,
      show i ≠ 1 by omega, show i ≠ 6 by omega, show ¬i < 12 by omega, value]
    exact strength_read (y t l) _ _

private theorem specializes {t : ℝ} (p : Parameters t)
    (hi : zeroRow [(-1, 0), (1, 256^2 + 256^3)] = true) (l : ℝ) :
    Specializes (x t) l (y t l) := by
  have he : (Input.constant : ℝ) + eval (y t l) Input.tail = 0 := by
    rw [poly_eval _ (by decide)]
    exact p.eq
  refine ⟨energy_ok p l, he, fun i => ?_⟩
  have hp := preliminary t l
  have hinv := Scaled.check_ok hp (by decide : Input.constant ≠ 0) he hi
  simp only [eval_cons, eval_nil, mono_zero, mono_add_unit _ (256^2) 3 (by decide),
    mono_unit, Int.cast_neg, Int.cast_one, mul_one, one_mul, add_zero] at hinv
  change -1 + t * QuarticExample.read Input.invn t = 0 at hinv
  have hv : QuarticExample.read Input.invn t = t⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
  by_cases h : i = 3
  · subst i
    have hu := hp 3
    rw [ite_eq_left rfl, hv] at hu
    exact hu
  · simpa only [h, ite_false] using hp i

/-- All six rows with the quadratic pair retained in the reconstruction.
The degree-four activation leaves these identities unchanged. -/
public theorem Parameters.p5 {t : ℝ} (p : Parameters t)
    (hi : zeroRow [(-1, 0), (1, 256^2 + 256^3)] = true) (hc : check = true) :
    Pressure.P5 (exampleData t) Set.univ :=
  QuarticExample.activate_P5 (p5_of_check (inputs_ok p) p.riccati
    (fun l => ⟨y t l, specializes p hi l⟩) hc)

end
end QS.ClockQuadraticExample
