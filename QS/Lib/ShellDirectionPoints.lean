module

public import QS.Lib.ShellDirectionParam
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Independence of the eight remainders on H = 0. Evaluate first on
the two vertical points, then the angular pair, then the two pairs on I.
All calculations are in characteristic zero. -/

@[expose] public section

namespace QS.IndependentClock.Shell.Direction

noncomputable section

open Polynomial

private theorem signs {y z : ℂ} (h : ∀ j : ℂ, j^2+1 = 0 → y + j*z = 0) :
    y = 0 ∧ z = 0 := by
  have h₁ := h Complex.I (by simp)
  have h₂ := h (-Complex.I) (by simp)
  constructor
  · linear_combination (h₁+h₂)/2
  apply (mul_eq_zero.mp (show Complex.I*z = 0 by linear_combination (h₁-h₂)/2)).resolve_left
  exact Complex.I_ne_zero

private theorem pair {a b c y z : ℂ} (ha : a ≠ 0) (hd : b^2-4*a*c ≠ 0)
    (h : ∀ t : ℂ, a*t^2 + b*t + c = 0 → y + z*t = 0) :
    y = 0 ∧ z = 0 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*c) (by decide : 0 < 2)
  have hn : r ≠ 0 := by intro he; rw [← hr,he] at hd; simp at hd
  have he (q : ℂ) (hq : q^2 = b^2-4*a*c) : 2*a*y + z*(-b+q) = 0 := by
    have hv := h ((-b+q)/(2*a)) (by field_simp; linear_combination hq)
    field_simp at hv
    linear_combination hv
  have h₁ := he r hr
  have h₂ := he (-r) (by rw [neg_sq,hr])
  have hz : z = 0 :=
    (mul_eq_zero.mp (show z*r = 0 by linear_combination (h₁-h₂)/2)).resolve_right hn
  exact ⟨(mul_eq_zero.mp (show a*y = 0 by linear_combination h₁/2 - ((-b+r)/2)*hz)).resolve_left ha,hz⟩

variable {c : Fin 8 → ℚ} {g : Poly}

/-- Specialize a polynomial identity on a parametrization at a point of H. -/
private theorem at_cut (z : Fin 6 → ℂ[X]) (t : ℂ)
    (h : MvPolynomial.aeval z (remainder c + g * H) = 0)
    (ht : eval t (z 4) = eval t (z 0) + eval t (z 2)) :
    rest c (eval t (z 0)) (eval t (z 1)) (eval t (z 2)) (eval t (z 3)) (eval t (z 5)) = 0 := by
  let e := (aeval t : ℂ[X] →ₐ[ℂ] ℂ).restrictScalars ℚ
  have h' := congrArg e h
  rw [MvPolynomial.comp_aeval_apply,map_zero] at h'
  change MvPolynomial.aeval (fun i => eval t (z i)) (remainder c + g * H) = 0 at h'
  rw [map_add,map_mul,eval_remainder,H,map_sub,map_add] at h'
  simpa only [MvPolynomial.aeval_X,ht,sub_self,mul_zero,add_zero] using h'

private theorem zero_coeff {r : ℚ} (h : algebraMap ℚ ℂ r = 0) : r = 0 :=
  (algebraMap ℚ ℂ).injective (h.trans (map_zero _).symm)

private theorem first (h : onV (remainder c + g * H)) : c 0 = 0 ∧ c 1 = 0 := by
  have he (j : ℂ) (hj : j^2+1 = 0) :
      algebraMap ℚ ℂ (c 0) + j*(2*algebraMap ℚ ℂ (c 1)) = 0 := by
    have ht := at_cut _ 0 (h j hj) (by simp [vertical,tuple])
    norm_num [vertical,tuple,rest] at ht
    change algebraMap ℚ ℂ (c 0) + algebraMap ℚ ℂ (c 1)*(2*j) = 0 at ht
    linear_combination ht
  obtain ⟨h₀,h₁⟩ := signs he
  exact ⟨zero_coeff h₀,zero_coeff ((mul_eq_zero.mp h₁).resolve_left (by norm_num))⟩

private theorem second (h : onA (remainder c + g * H)) : c 2 = 0 ∧ c 3 = 0 := by
  let y := algebraMap ℚ ℂ (c 2)
  let z := algebraMap ℚ ℂ (c 3)
  have he (t : ℂ) (ht : 2*t^2 + (-8)*t + 1 = 0) : 2*y + (4*z-8*y)*t = 0 := by
    have h₁ := at_cut _ t h (by
      norm_num [angle,tuple]
      linear_combination -ht)
    norm_num [angle,tuple,rest] at h₁
    have hu : 1-2*t^2 ≠ 0 := by
      intro hz
      have ht' : t = 1/4 := by linear_combination -(ht+hz)/8
      rw [ht'] at hz
      norm_num at hz
    apply (mul_eq_zero.mp (show (1-2*t^2)^14 * (2*y + (4*z-8*y)*t) = 0 from ?_)).resolve_left
      (pow_ne_zero _ hu)
    change y*(1-2*t^2)^15 + z*(1-2*t^2)^14*(1+2*t^2-4*t) = 0 at h₁
    linear_combination h₁ + (1-2*t^2)^14*(y-z)*ht
  obtain ⟨h₀,h₁⟩ := pair (by norm_num) (by norm_num) he
  exact ⟨zero_coeff (show y = 0 by linear_combination h₀/2),
    zero_coeff (show z = 0 by linear_combination h₁/4+h₀)⟩

private theorem third (h : onI (remainder c + g * H))
    (h₀ : c 0 = 0) (h₁ : c 1 = 0) (h₂ : c 2 = 0) (h₃ : c 3 = 0) :
    c 4 = 0 ∧ c 5 = 0 ∧ c 6 = 0 ∧ c 7 = 0 := by
  let A := algebraMap ℚ ℂ (c 4)
  let B := algebraMap ℚ ℂ (c 5)
  let D := algebraMap ℚ ℂ (c 6)
  let E := algebraMap ℚ ℂ (c 7)
  have he (j : ℂ) (hj : j^2+1 = 0) :
      (12*A+j*(-12*D-E) = 0) ∧ (12*B-36*D-2*E+j*(-4*E) = 0) := by
    have hd : (2+4*j)^2-4*12*j ≠ 0 := by
      intro hz
      have h' : j = -3/8 := by linear_combination hj/2 - hz/32
      rw [h'] at hj
      norm_num at hj
    refine pair (a := 12) (by norm_num) hd ?_
    intro t ht
    have hx : 1+4*t ≠ 0 := by
      intro hz
      have h' : (1:ℂ) = 0 := by linear_combination 4*ht - (12*t+4*j-1)*hz
      exact one_ne_zero h'
    have ha : -t = (1+4*t)*(-j-3*t) := by linear_combination ht
    have hq := at_cut _ t (h j hj) (by
      norm_num [iso,tuple]
      linear_combination j*ht - (1+4*t)*hj)
    norm_num [iso,tuple,rest,h₀,h₁,h₂,h₃] at hq
    set x := 1+4*t
    rw [← mul_neg] at hq
    change A*x^15+B*x^14*(t*x)+D*x^14*(-t)+E*x^13*(t*x)^2 = 0 at hq
    rw [ha] at hq
    have hp : (A-j*D)+(B-3*D)*t+E*t^2 = 0 := by
      apply (mul_eq_zero.mp (show x^15*((A-j*D)+(B-3*D)*t+E*t^2) = 0 by
        linear_combination hq)).resolve_left (pow_ne_zero _ hx)
    linear_combination 12*hp-E*ht
  obtain ⟨ha,hd⟩ := signs (fun j hj => (he j hj).1)
  obtain ⟨hb,he'⟩ := signs (fun j hj => (he j hj).2)
  have he₀ : E = 0 := by linear_combination -he'/4
  have hd₀ : D = 0 := by linear_combination -(hd+he₀)/12
  exact ⟨zero_coeff (show A = 0 by linear_combination ha/12),
    zero_coeff (show B = 0 by linear_combination hb/12 + 3*hd₀ + he₀/6),
    zero_coeff hd₀, zero_coeff he₀⟩

theorem independent (h : Vanishes (remainder c + g * H)) : remainder c = 0 := by
  obtain ⟨h₀,h₁⟩ := first h.V
  obtain ⟨h₂,h₃⟩ := second h.A
  obtain ⟨h₄,h₅,h₆,h₇⟩ := third h.I h₀ h₁ h₂ h₃
  simp [remainder,rest,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

end
end QS.IndependentClock.Shell.Direction
