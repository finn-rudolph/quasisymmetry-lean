module

public import QS.Proofs.ClockLinearExampleGeometry
public import QS.Proofs.ClockLinearExampleSound
import QS.Proofs.QuarticExampleInputs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-! Links between the signed conic and the reconstruction. Reuse the
differential chart of the auxiliary conic only for k, its reciprocals,
σ and the rates. Supply the actual n, τ, source profiles and both
transported pairs before the first shape step. -/

namespace QS.ClockLinearExample

open Cert PressureInput PressureQuartic Quartic Quartic.Tables Quartic.Ellipse
open QuarticExample.Lower (Given)
open QuarticExample (Scaled)
open ClockQuadraticExample (energy)

noncomputable section

variable (b : Bool)

private def x := vars (base b) (A b) (w b)

private theorem strength_ok (i j : ℕ) (hj : j ≤ 4) (l : ℝ) :
    (exampleData b).profiles.b i j = val (x b) l (sources.P.b i j) := by
  by_cases h : i+j ≤ 3 ∧ j % 2 = 0
  · simp only [sources, h]
    exact b_value (a := 2) (base b) (A b) (w b) i j (by omega) l
  · simp only [sources, h, ite_false, val_nil]
    change (strength (radiusSq b) i j : ℝ) = 0
    unfold strength
    split <;> first | exact Rat.cast_zero | omega

private theorem pair_ok (j i : ℕ) (hi : i = 7 ∨ i = 8)
    (hv : ∀ l, x b i l = multiplier b j) (l : ℝ) :
    (exampleData b).modes.a j 1 l = val (x b) l (sine i) ∧
    (exampleData b).modes.b j 1 l = val (x b) l (cosine i) := by
  have h0 : x b 0 l = (base b).k l := rfl
  have h5 : x b 5 l = A b := rfl
  have h6 : x b 6 l = z (base b) (w b) l := rfl
  simp only [exampleData, ite_true, sine, cosine, val, eval_cons, eval_nil, eta_eq, ξ,
    PressureData.kSq, mono_add_unit _ (256^0 + 256^6) i (by rcases hi with rfl | rfl <;> decide),
    mono_add_unit _ (256^0 + 256^0) i (by rcases hi with rfl | rfl <;> decide),
    mono_add_unit _ (256^5) i (by rcases hi with rfl | rfl <;> decide),
    mono_add_unit _ (256^0) 6 (by decide), mono_add_unit _ (256^0) 0 (by decide),
    mono_unit, h0, h5, h6, hv]
  push_cast
  constructor <;> ring

private theorem sources_ok : QInsOk (x b) Set.univ (exampleData b) sources := by
  have item (i : ℕ) (l : ℝ) (_ : l ∈ Set.univ) := (val_atom (x b) l i).symm
  have empty (l : ℝ) (_ : l ∈ Set.univ) := (val_nil (x := x b) (l := l)).symm
  have early (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 2) (l : ℝ) :
      (exampleData b).modes.a j j l = val (x b) l (sources.P.a j) ∧
      (exampleData b).modes.b j j l = val (x b) l (sources.P.bm j) := by
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · exact pair_ok b 1 7 (.inl rfl) (fun _ => rfl) l
    · simp [exampleData, sources, val_nil]
  have thirdPair := pair_ok b 3 8 (.inr rfl) (fun _ => rfl)
  refine ⟨⟨fun i j _ h l _ => strength_ok b i j (by omega) l, ?_, ?_, ?_,
    item 12, item 13, empty, empty, item 16, empty, fun j h1 h2 l _ => (early j h1 h2 l).1,
    fun j h1 h2 l _ => (early j h1 h2 l).2⟩,
    fun i j h l _ => strength_ok b i j (by omega) l, ?_, fun l _ => (thirdPair l).1,
    fun l _ => (thirdPair l).2, empty, empty⟩
  all_goals intro l _
  · simp only [sources, val, eval_cons, eval_nil, mono_unit]
    change (profile b).n = (↑(-2 : ℤ)) * w b + 0
    push_cast
    rw [add_zero, ratio]
  · simp only [sources, val, eval_cons, eval_nil, mono_unit]
    change (n b)⁻¹ = (↑(-1 : ℤ)) * (-n b)⁻¹ + 0
    simp
  · change 0 / n b ^ 2 = val (x b) l []
    rw [val_nil, zero_div]
  · change 2 * 0 * (profile b).I₂ - 0 = val (x b) l []
    simp [val_nil]

private theorem tau_ok (m : ℕ) :
    Rep (x b) Set.univ m (Pressure.axial (exampleData b).τ) inputs.τ := by
  apply rep_axial
  intro l _
  have ht : (exampleData b).τ l = -w b / (base b).kSq l := by
    change (profile b).I₂ + (1 - -2) * A b * w b - w b / QuarticExample.K (A b) (w b) l = _
    rw [show (base b).kSq l = QuarticExample.K (A b) (w b) l from
      QuarticExample.conic_square (large b) _ _ _ l]
    simp only [profile, w]
    ring
  simp only [ht, val, eval_cons, eval_nil, mono_add_unit _ (256^1 + 256^1) 2 (by decide),
    mono_add_unit _ (256^1) 1 (by decide), mono_unit, Nat.cast_one, one_mul]
  change -w b / (base b).kSq l =
    (↑(-1 : ℤ)) * (((base b).k l)⁻¹ * ((base b).k l)⁻¹ * w b) + 0
  simp only [PressureData.kSq, div_eq_mul_inv, ← inv_pow]
  push_cast
  ring

private theorem inputs_ok : InsOk (x b) Set.univ (exampleData b) 4 inputs := by
  have h : Given (base b) Set.univ (↑(2 : ℕ)) (A b) (w b) 0 := by
    push_cast
    exact ⟨base_regular b, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩, form b⟩
  have hi := QuarticExample.Lower.input_ok h (n := 4) (by decide) le_rfl
  have hq := sources_ok b
  refine ⟨hi.pos, hi.env, hi.k, tau_ok b, hi.σ, hi.ki, hi.k2i, ?_,
    rep_density4 hq le_rfl, rep_longitudinal4 hq le_rfl, rep_radial4 hq,
    rep_angular hq.P le_rfl, rep_speed hq.P (by decide)⟩
  intro l _
  simp only [inputs, val, eval_cons, eval_nil, mono_add_unit _ (256^1) 4 (by decide),
    mono_unit, add_zero]
  change (n b)⁻¹ * ((base b).k l)⁻¹ =
    (↑(-1 : ℤ)) * (((base b).k l)⁻¹ * (-n b)⁻¹)
  simp [mul_comm]

private theorem energy_ok (l : ℝ) :
    x b 6 l ^ 2 = val (x b) l energy := by
  have hs := (path b).sq (Set.mem_univ l)
  rw [eta_eq, mul_pow, PressureData.kSq] at hs
  have hk := ((base_regular b).positive l (Set.mem_univ _)).ne'
  simp only [energy, val, eval_cons, eval_nil, mono_add_unit _ (256^0) 0 (by decide),
    mono_add_unit _ (256^1) 1 (by decide), mono_unit]
  change z (base b) (w b) l ^ 2 =
    (↑(-1 : ℤ)) * ((base b).k l * (base b).k l) +
    (↑(-1 : ℤ) * (((base b).k l)⁻¹ * ((base b).k l)⁻¹) + (↑(2 : ℤ) * A b + 0))
  push_cast
  field_simp
  linear_combination hs

/-! Substitution after the last derivative. -/

private def y (l : ℝ) (i : ℕ) :=
  if i = 0 then n b else if i = 10 then x b 0 l else x b i l

private theorem unchanged (l : ℝ) (i : ℕ) (h : i ≠ 0) (h' : i ≠ 10) :
    Scaled.Represents (y b l) ⟨1, atom i⟩ (x b i l) := by
  simp [Scaled.Represents, atom, mono_unit, y, h, h']

private theorem encode (l : ℝ) (q : ℚ) (e : ℕ) (he : e < 256) {v : ℝ}
    (hv : v = (q : ℝ) * n b ^ e) :
    (term q e).Represents (y b l) v := by
  rw [hv]
  exact term_ok (y b l) q he

private theorem curvature (l : ℝ) (sample : Bool)
    (hk : sample = true → (exampleData b).k l = 2 * n b) :
    (assign b sample 0).Represents (y b l) (x b 0 l) ∧
    (assign b sample 1).Represents (y b l) (x b 1 l) := by
  cases sample
  · refine ⟨?_, unchanged b l 1 (by decide) (by decide)⟩
    change Scaled.Represents (y b l) ⟨1, atom 10⟩ (x b 0 l)
    simp only [Scaled.Represents, atom, eval_cons, eval_nil, mono_unit, Nat.cast_one,
      Int.cast_one, one_mul, add_zero]
    rfl
  · refine ⟨encode b l 2 1 (by decide) ?_,
      encode b l (1/(2*fourthPower (radiusSq b))) 3 (by decide) ?_⟩
    · change (exampleData b).k l = _
      rw [hk rfl, pow_one, Rat.cast_ofNat]
    · change ((exampleData b).k l)⁻¹ = _
      rw [hk rfl]
      push_cast
      rw [← n_fourth]
      have := (pos b).ne'
      field_simp

private theorem assignment (l : ℝ) (sample : Bool)
    (hk : sample = true → (exampleData b).k l = 2 * n b) (i : ℕ) :
    (assign b sample i).Represents (y b l) (x b i l) := by
  by_cases hi : i < 20
  · interval_cases i
    · exact (curvature b l sample hk).1
    · exact (curvature b l sample hk).2
    all_goals try exact unchanged b l _ (by decide) (by decide)
    · refine encode b l (-1/2) 1 (by decide) ?_
      change w b = _
      simp only [w]
      push_cast
      ring
    · refine encode b l (-1/fourthPower (radiusSq b)) 3 (by decide) ?_
      change (-n b)⁻¹ = _
      push_cast
      rw [← n_fourth]
      have := (pos b).ne'
      field_simp
    · exact encode b l (alpha (radiusSq b)) 2 (by decide) (A_eq b)
    · exact encode b l (linear (radiusSq b)) 1 (by decide) (by rw [pow_one]; rfl)
    · exact encode b l (cubic b) 1 (by decide) (by rw [pow_one]; rfl)
    · exact encode b l 0 0 (by decide) (by rw [Rat.cast_zero, zero_mul]; rfl)
    · refine encode b l (3/2*alpha (radiusSq b)) 3 (by decide) ?_
      change 3/2 * A b * n b = _
      rw [A_eq]
      push_cast
      ring
    · refine encode b l (current (radiusSq b)*alpha (radiusSq b)) 3 (by decide) ?_
      change (current (radiusSq b) : ℝ) * A b * n b = _
      rw [A_eq, Rat.cast_mul]
      ring
    · exact encode b l (slope (radiusSq b)) 0 (by decide) (by rw [pow_zero, mul_one]; rfl)
  · simp only [assign, hi, ite_false, x, vars, show i ≠ 0 by omega, show i ≠ 1 by omega,
      show i ≠ 6 by omega, show ¬i < 12 by omega, value]
    exact encode b l _ 0 (by decide) (by rw [pow_zero, mul_one]; rfl)

private theorem specializes (l : ℝ) (sample : Bool)
    (hk : sample = true → (exampleData b).k l = 2 * n b) :
    Specializes (x b) l (y b l) b sample :=
  ⟨energy_ok b l, (pos b).ne', n_fourth b, assignment b l sample hk⟩

private theorem general_point (l : ℝ) : ∃ v, Specializes (x b) l v b false :=
  ⟨y b l, specializes b l false (by simp)⟩

public theorem p4 (hc : lower b = true) : Pressure.P4 (exampleData b) Set.univ :=
  p4_of_check (inputs_ok b) (riccati b) (general_point b) hc

/-- Both failures occur together on the lift, whenever k = 2n. -/
public theorem lifted_rows (hc : upper = true) (l : ℝ)
    (hk : (exampleData true).k l = 2 * n true) :
    (∀ s, Pressure.C (exampleData true) 4 3 s = 0) ∧
    Pressure.C (exampleData true) 4 2 l ≠ 0 ∧ Pressure.Q (exampleData true) 4 l ≠ 0 :=
  upper_of_check (inputs_ok true) (pos true).ne' (general_point true)
    (specializes true l true (fun _ => hk)) hc

end
end QS.ClockLinearExample
