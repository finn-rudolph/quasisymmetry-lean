module

public import QS.Lib.ParticularAlgJets
public import QS.Lib.ParticularAlgPolar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two highest coefficients in the tilt variable expressed in
G and J. No division by a component, even if one vanishes identically. -/

@[expose] public section

namespace QS.ParticularAlg.Tilt

open Cert RowLift Symbols TaylorField

noncomputable section

def profile (c : ℕ → ℂ) : Germ :=
  2 - 4 * algebraMap ℂ Germ (c 25) + 2 * algebraMap ℂ Germ (c 27) - algebraMap ℂ Germ (c 37)

def norm (p T : Germ) := p^2 + T^2

def ang (E : Derivation ℂ Germ Germ) (p T : Germ) := p * E T - T * E p

variable {c : ℕ → ℂ} {k n x p T : Germ} {E : Derivation ℂ Germ Germ}

theorem norm_deriv (E : Derivation ℂ Germ Germ) (p T : Germ) :
    E (norm p T) = 2 * p * E p + 2 * T * E T := by
  rw [norm, map_add, Origin.d_sq, Origin.d_sq]

theorem norm_second (E : Derivation ℂ Germ Germ) (p T : Germ) :
    E (E (norm p T)) = 2 * (E p * E p + p * E (E p) + E T * E T + T * E (E T)) := by
  rw [norm_deriv]
  simp only [map_add, E.leibniz, smul_eq_mul, d_num E 2]
  ring

theorem ang_deriv (E : Derivation ℂ Germ Germ) (p T : Germ) :
    E (ang E p T) = p * E (E T) - T * E (E p) := by
  simp only [ang, map_sub, E.leibniz, smul_eq_mul]
  ring

theorem profile_deriv (E : Derivation ℂ Germ Germ) (c : ℕ → ℂ) :
    E (profile c) = 0 := by
  simp only [profile, map_sub, map_add, E.leibniz, E.map_algebraMap,
    smul_eq_mul, d_num E 2, d_num E 4]
  ring

theorem profile_real (c : ℕ → ℂ) (hr : ∀ i, (c i).im = 0) :
    laurentConj (profile c) = profile c := by
  have he (i : ℕ) : laurentConj (algebraMap ℂ Germ (c i)) = algebraMap ℂ Germ (c i) := by
    rw [LaurentSeries.algebraMap_apply]
    ext m
    simp [laurentConj, coeff_laurentMap, HahnSeries.C, HahnSeries.coeff_single,
      Complex.ext_iff]
    split <;> simp [hr]
  simp only [profile, map_sub, map_add, map_mul, map_ofNat, he]

theorem Q_edge (h : eval (high c E k n p T) (Weight.top weight 2 jet_Q2_0) = 0) :
    4 * E (E (norm p T)) - 2 * E (norm p T) + profile c * k^2 = 0 := by
  rw [radial_eq] at h
  simp only [high, dval, input, last₂] at h
  rw [norm_second, norm_deriv]
  unfold profile
  linear_combination h

theorem C_edge (h : eval (high c E k n p T) (Weight.top weight 3 angularRow) = 0) :
    2 * E (E (ang E p T)) - 11 * E (ang E p T) + 14 * ang E p T = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  rw [angular_eq] at h
  simp only [high, input, last₂, last₃] at h
  rw [ang_deriv]
  simp only [ang, map_sub, E.leibniz, smul_eq_mul]
  linear_combination (1/12) * h

theorem consequences (h : Motion k n x p T E) (hx : x ∉ alg k)
    (hq : eval (initial c k n x p T) jet_Q2_0 = 0)
    (hc : eval (initial c k n x p T) angularRow = 0) :
    (∃ a b, eval (low c E k n p T a b) jet_Q2_0 = 0) ∧
    4 * E (E (norm p T)) - 2 * E (norm p T) + profile c * k^2 = 0 ∧
    2 * E (E (ang E p T)) - 11 * E (ang E p T) + 14 * ang E p T = 0 := by
  obtain ⟨a, b, hs⟩ := h.all_jets c
  obtain ⟨h₀, h₂⟩ := (Weight.eval_term radial_fits radial_slots hs).vanishes hx hq
  have h₃ := ((Weight.eval_term angular_fits angular_slots hs).vanishes hx hc).2
  exact ⟨⟨a, b, h₀⟩, Q_edge h₂, C_edge h₃⟩

end

end QS.ParticularAlg.Tilt
