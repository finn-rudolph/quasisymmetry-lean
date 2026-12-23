module

public import QS.Lib.ClockMixedJetChange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! The normalized Euler operators, harmonic phases and profile slots.
The same substitutions apply whether the first amplitude vanishes or not. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open Polynomial (C X)

noncomputable section

variable {s : Scaled} {j : JetData} {r : State} {a b : ℂ}

structure Scales (s : Scaled) (j : JetData) (r : State) : Prop extends Spin s where
  x : j.x = C (-Complex.I*s.n)*r.x
  P : j.P = C (Complex.I*s.n)*r.P
  y : j.y = C s.t*r.y
  z : j.Z = C (s.n/s.t)*r.z

theorem normalize (h : Scaled.Check s j a b 6) :
    ∃ r, Scales s j r ∧ Start (input s a b) r := by
  have hn := h.nn
  have ht : s.t ≠ 0 := fun he => h.ng (by rw [← h.spin,he]; norm_num)
  let x := C (-Complex.I*s.n)⁻¹*j.x
  let P := C (Complex.I*s.n)⁻¹*j.P
  let y := C s.t⁻¹*j.y
  let z := C (s.n/s.t)⁻¹*j.Z
  have aux (c : ℂ) (hc : c ≠ 0) (p : Polynomial ℂ) : p = C c*(C c⁻¹*p) := by
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  refine ⟨⟨x,P,y,z⟩,⟨⟨hn,ht,h.spin⟩,aux _ (by simp [hn]) _,aux _ (by simp [hn]) _,
    aux _ ht _,aux _ (div_ne_zero hn ht) _⟩,?_⟩
  have hp := h.p
  simp only [JetData.Starts,JetData.p,Polynomial.coeff_add,h.x.1,h.x.2] at hp
  have hp₀ := eq_neg_of_add_eq_zero_left hp.1
  have hp₁ := eq_sub_of_add_eq hp.2
  constructor <;> constructor <;>
    simp only [x,P,y,z,input,Polynomial.coeff_C_mul,h.x.1,h.x.2,h.y.1,h.y.2,h.z.1,h.z.2,
      hp₀,hp₁] <;> field_simp; ring

namespace Scales

variable (h : Scales s j r)
include h

theorem p : j.p = C (Complex.I*s.n)*r.p := by
  rw [JetData.p,h.P,h.x,State.p,neg_mul,map_neg]
  ring

theorem invK : j.h = C (s.n/s.t)*r.h := by
  rw [JetData.h,h.z,State.h,mul_left_comm]

omit h in
theorem flow_aux (s : Scaled) (c : ℂ) (p : Polynomial ℂ) :
    s.base.D (C c*p) = C (Complex.I*s.n*c)*flow p := by
  rw [Parameters.D,Polynomial.derivative_mul,Polynomial.derivative_C,flow]
  change C (-Complex.I*s.n)*X* _ = _
  rw [neg_mul,map_neg,map_mul _ (Complex.I*s.n) c]
  ring

theorem p_iter (m : ℕ) :
    s.base.D^[m] j.p = C ((Complex.I*s.n)^(m+1))*flow^[m] r.p := by
  induction m with
  | zero => simpa using h.p
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,flow_aux,
      pow_succ' _ (m+1)]

theorem y_iter (m : ℕ) :
    (j.dy s.base)^[m] j.y = C ((Complex.I*s.n)^m*s.t)*r.dy^[m] r.y := by
  induction m with
  | zero => simpa using h.y
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',JetData.dy,ih,
      flow_aux,h.P,State.dy,pow_succ']
    simp only [map_mul]
    ring

theorem basic (a b : ℂ) {i : ℕ} (hi : i < 19) :
    s.slots j i = C (factor s (wt i)) * r.slot (input s a b) s.I₄ i := by
  rw [Scaled.slots,ite_eq_left hi,JetData.slots,State.slot,wt]
  by_cases hu : i < 4
  · interval_cases i <;> norm_num [factor,Scaled.base]
  rw [ite_eq_right hu]
  have h₂ : ¬ i < 2 := by omega
  have h₃ : i ≠ 2 := by omega
  have h₄ : i ≠ 3 := by omega
  simp only [h₂,h₃,h₄,↓reduceIte]
  by_cases hx : i = 4
  · simp [hx,factor,h.x,mul_comm]
  simp only [hx,hi,↓reduceIte]
  split
  · rw [h.p_iter]
    simp only [factor,zpow_zero,mul_one,← Nat.cast_one (R := ℤ),← Nat.cast_add,zpow_natCast,
      mul_pow]
    congr 2; ring
  · rw [h.y_iter]
    simp only [factor,zpow_natCast,zpow_one,mul_pow]
    congr 2; ring

theorem cos (a b u : ℂ) (m : ℕ) :
    s.cos j m u = C (factor s (wave m 1))*r.cos (input s a b) m u := by
  rw [Scaled.cos,h.z,mul_pow,← map_pow,State.cos]
  have he : Complex.I*u/s.n*(s.n/s.t)^m = factor s (wave m 1)*u := by
    rw [factor,wave]
    simp only [zpow_sub₀ h.nn,zpow_neg,zpow_natCast,zpow_one,div_eq_mul_inv]
    ring
  rw [← mul_assoc,← map_mul,he,map_mul,mul_assoc,mul_assoc,mul_assoc]
  rfl

theorem sin (a b u : ℂ) (m : ℕ) :
    s.sin j m u = C (factor s (wave m 0))*r.sin (input s a b) m u := by
  rw [Scaled.sin,h.z,mul_pow,← map_pow,State.sin]
  have he : u/s.n*(s.n/s.t)^m = factor s (wave m 0)*u := by
    rw [factor,wave]
    simp only [zpow_sub₀ h.nn,zpow_neg,zpow_natCast,zpow_one,zpow_zero,div_eq_mul_inv]
    ring
  rw [← mul_assoc,← map_mul,he,map_mul,mul_assoc,mul_assoc,mul_assoc]
  rfl

def raw (s : Scaled) (j : JetData) (i : ℕ) :=
  if i = 39 then j.h else s.slots j i

theorem slot (a b : ℂ) (i : ℕ) (hi : i ≤ 39) :
    raw s j i = C (factor s (wt i)) * r.slot (input s a b) s.I₄ i := by
  by_cases he : i = 39
  · subst i
    change j.h = C (factor s ⟨1,-1,0⟩)*r.h
    simp [h.invK,factor,div_eq_mul_inv]
  rw [raw,ite_eq_right he]
  by_cases hl : i < 19
  · exact h.basic a b hl
  have : 19 ≤ i := by omega
  have : i < 39 := by omega
  interval_cases i
  · exact h.cos a b s.A 1
  · exact h.sin a b s.A 1
  · exact h.cos a b s.B 2
  · exact h.sin a b s.B 2
  · norm_num [Scaled.slots,Scaled.profile,factor,wt,State.slot]
  · exact h.cos a b s.G 3
  all_goals norm_num [Scaled.slots,Scaled.profile,factor,wt,State.slot,input,div_eq_mul_inv,
    mul_comm]
  all_goals rfl

end Scales

end
end QS.ClockCurve.Curve.Mixed.Jet
