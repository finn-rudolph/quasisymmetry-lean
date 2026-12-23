module

public import QS.Lib.ActiveClockFieldPolarSound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Populate the two polar solves with the actual formal derivative. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Cert RowLift LaurentSeries Pressure

noncomputable section

def phasePoint {K : Type*} [Field K] (y : ℕ → K) (δ : Derivation ℤ K K) (a w : K)
    (i : ℕ) : K :=
  match i with
  | 40 => a
  | 41 => w
  | 42 => δ w
  | 43 => (24 * (y 5 ^ 2 + y 12 ^ 2))⁻¹
  | 44 => δ a + 2 * a ^ 2
  | 45 => δ (δ w) + 4 * a * δ w
  | 46 => δ (δ a + 2 * a ^ 2)
  | 47 => δ (δ (δ w) + 4 * a * δ w)
  | 48 => δ (δ (δ a + 2 * a ^ 2))
  | _ => y i

variable {K : Type*} [Field K] {y : ℕ → K} {δ : Derivation ℤ K K} {a w : K}

theorem phase_model (h : Model y δ) (a w : K) : Model (phasePoint y δ a w) δ :=
  ⟨h.d_k, h.d_ki, h.d_x, h.d_P0, h.d_P1, h.d_P2, h.d_P3, h.d_P4, h.d_P5,
    h.d_T0, h.d_T1, h.d_T2, h.d_T3, h.d_T4, h.d_T5, h.d_a, h.d_b, h.d_c, h.d_d,
    h.d_nu, h.d_ni, h.d_b20, h.d_b11, h.d_b02, h.d_c30, h.d_c21, h.d_c12, h.d_I2,
    h.d_I4, h.d_pp, h.guard_k, h.guard_nu⟩

theorem phase_eval (y : ℕ → K) (δ : Derivation ℤ K K) (a w : K)
    {p : CPoly} (h : orAll p < 256 ^ 40) :
    eval (phasePoint y δ a w) p = eval y p := by
  apply eval_match
  intro i hi
  have hi' : i < 40 := by
    by_contra! h'
    exact hi (by rw [digit, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) h'))])
  unfold phasePoint
  split <;> first | rfl | omega

theorem phase_reduced (h : Reduced y) (δ : Derivation ℤ K K) (a w : K) :
    Reduced (phasePoint y δ a w) :=
  ⟨(phase_eval y δ a w (p := jet_Q2_0) (by decide +kernel)).trans h.q,
    (phase_eval y δ a w (p := jet_C_0) (by decide +kernel)).trans h.c,
    (phase_eval y δ a w (p := jet_M_0) (by decide +kernel)).trans h.m⟩

theorem phase_orbit [CharZero K] (h : Model y δ) (he : Reduced y)
    (hg : y 5 ^ 2 + y 12 ^ 2 ≠ 0)
    (hp : δ (y 5) = a * y 5 - w * y 12) (hy : δ (y 12) = a * y 12 + w * y 5) :
    Orbit (phasePoint y δ a w) δ := by
  refine ⟨phase_model h a w, phase_reduced he δ a w, hp, hy, ?_, rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simp only [phasePoint]; ring
  · simp only [phasePoint]; ring
  · simp only [phasePoint]
    have hG : δ (y 5 ^ 2 + y 12 ^ 2) = 2 * a * (y 5 ^ 2 + y 12 ^ 2) := by
      rw [map_add, pow_two, pow_two, Derivation.leibniz, Derivation.leibniz, hp, hy]
      simp only [smul_eq_mul]
      ring
    rw [Derivation.leibniz_inv, Derivation.leibniz, hG]
    simp only [show δ 24 = 0 by simpa using δ.map_natCast 24, smul_eq_mul, mul_zero, add_zero]
    field_simp
  · simp only [phasePoint]
    field_simp

def polarPoint (d : PressureData) (s : ℝ) : ℕ → ℂ⸨X⸩ :=
  phasePoint (jetVars d s) laurentD.intDeriv
    (radial (taylorAt d.pD s) (taylorAt d.Yc s)) (angular (taylorAt d.pD s) (taylorAt d.Yc s))

theorem polar_orbit {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}
    (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r) (he : PilotEquations d s)
    (hg : taylorAt d.Gc s ≠ 0) : Orbit (polarPoint d s) laurentD.intDeriv := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  rw [Gc_eq hr hs] at hg
  exact phase_orbit (jet_model hr hs h) (reduced hr hs h he) hg (rate_eq hg).1 (rate_eq hg).2

end

end QS.ActiveClock.Polar
