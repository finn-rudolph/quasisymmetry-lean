module

public import QS.Lib.ParticularAlgConic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The first-order system when the norm is prescribed.
All quantities are in the Laurent field of the original germ. -/

@[expose] public section

namespace QS.ParticularAlg.Speed

open Cert RowLift Symbols Tilt LaurentSeries

noncomputable section

def alpha (x p g U : Germ) := (p-x)*U/(2*g)
def beta (p T : Germ) := (p * derivative ℂ T - T * derivative ℂ p) / norm p T

def rhs (k n x p T i b pp d f g U V : Germ) :=
  let a := alpha x p g U
  equation k n x p T (a*p) (a*T) i b pp d f g ((p-x)*U)
    ((a*p-(x^2+W k n T))*U + (p-x)^2*V)

structure Rates (k n x p T U V : Germ) : Prop where
  hg : norm p T ≠ 0
  DG : derivative ℂ (norm p T) = (p-x)*U
  DU : derivative ℂ U = (p-x)*V
  DX : derivative ℂ x = x^2 + W k n T

variable {k n x p T i b pp d f U V : Germ}

theorem D_norm (p T : Germ) :
    derivative ℂ (norm p T) = 2 * p * derivative ℂ p + 2 * T * derivative ℂ T := by
  simpa only [relative_apply, div_one] using norm_deriv (relative 1) p T

theorem DD_norm (p T : Germ) :
    derivative ℂ (derivative ℂ (norm p T)) =
      2 * (derivative ℂ p * derivative ℂ p + p * derivative ℂ (derivative ℂ p) +
        derivative ℂ T * derivative ℂ T + T * derivative ℂ (derivative ℂ T)) := by
  simpa only [relative_apply, div_one] using norm_second (relative 1) p T

theorem Rates.components (h : Rates k n x p T U V) :
    derivative ℂ p = alpha x p (norm p T) U * p - beta p T * T ∧
    derivative ℂ T = alpha x p (norm p T) U * T + beta p T * p := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have he := h.DG
  rw [D_norm] at he
  have hg := h.hg
  unfold alpha beta
  constructor <;> rw [← he] <;> field_simp <;> unfold Tilt.norm <;> ring

theorem Rates.ddG (h : Rates k n x p T U V) :
    derivative ℂ (derivative ℂ (norm p T)) =
      (derivative ℂ p - (x^2 + W k n T))*U + (p-x)^2*V := by
  rw [h.DG, TaylorField.derivative_mul, map_sub, h.DU, h.DX]
  ring

def law (k n x p T i b pp d f : Germ) :=
  equation k n x p T (derivative ℂ p) (derivative ℂ T) i b pp d f (norm p T)
    (derivative ℂ (norm p T)) (derivative ℂ (derivative ℂ (norm p T)))

theorem Rates.solve (h : Rates k n x p T U V) (hq : law k n x p T i b pp d f = 0) :
    speedCoeff k n T (norm p T) U * beta p T = rhs k n x p T i b pp d f (norm p T) U V := by
  rw [law, h.ddG, h.DG, h.components.1, h.components.2] at hq
  unfold rhs speedCoeff
  unfold equation at *
  unfold Tilt.norm at *
  linear_combination -hq

def param (c : ℕ → ℂ) (j : ℕ) := algebraMap ℂ Germ (c j)

def fprof (c : ℕ → ℂ) := -1 + 2*param c 25 - 4*param c 27 - param c 37

theorem of_row {c : ℕ → ℂ} (ha : c 19 = 0) (hb : c 20 = 0)
    (h : eval (initial c k n x p T) jet_Q2_0 = 0) :
    law k n x p T (param c 35) (param c 26) (param c 37) (Tilt.profile c) (fprof c) = 0 := by
  rw [qForm_eq _ rfl (by simp [initial, input, ha]) (by simp [initial, input, hb])] at h
  rw [law, DD_norm, D_norm]
  simp only [dval, fval, initial, input] at h
  simp only [fprof, param, Tilt.profile]
  convert h using 2 <;> ring

end

end QS.ParticularAlg.Speed
