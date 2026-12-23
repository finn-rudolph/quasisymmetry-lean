module

public import QS.Lib.ParticularAlgStretchRate
public import QS.Lib.ParticularAlgCorner
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries Joint Speed Tilt

noncomputable section

variable {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}

namespace Stretch


variable (w : Deep V k x p T j) (r : Forced k n x p T i b pp 3 f H)
  (hi : i^2=H) (hb : b=0)


open Cert Symbols Rows

include w r hi hb

theorem radial :
    let a := Y k p T
    Lift k x p T j (D p*p⁻¹*x⁻¹) a ∧
    Lift k x p T j (D (D p)*p⁻¹*x⁻¹^2) (-(a*(a+1))) ∧
    Lift k x p T j (D (D (D p))*p⁻¹*x⁻¹^3) (3*a^2*(a+1)) := by
  have h₁ : Lift k x p T j (D p*p⁻¹*x⁻¹^1) (Y k p T) := by
    rw [pow_one,mul_right_comm,← div_eq_mul_inv]
    exact Prate w r hi hb
  have h₂ := step w r hi hb h₁
  rw [Yrate r,Nat.cast_one,show -2*Y k p T*(Y k p T+1)+Y k p T*(Y k p T+1) =
    -(Y k p T*(Y k p T+1)) by ring] at h₂
  have h₃ := step w r hi hb h₂
  rw [pow_one] at h₁
  refine ⟨h₁,h₂,?_⟩
  convert h₃ using 1
  rw [map_neg,Derivation.leibniz,map_add,Derivation.map_one_eq_zero,Yrate r,
    smul_eq_mul,smul_eq_mul]
  push_cast
  ring

omit r hi hb in
theorem mark {a a' : Germ} {m n : ℕ} (h : Lift k x p T j (a*p⁻¹^n*x⁻¹^m) a') :
    Pair V p⁻¹ (p*x⁻¹) (m+n) m a a' := by
  rw [Pair,pow_add,mul_pow]
  convert h.near w using 1
  rw [mul_mul_mul_comm,← mul_pow,inv_mul_cancel₀ w.toCone.pn,one_pow,one_mul,mul_assoc]

omit r hi hb in
theorem markOne {a a' : Germ} {m : ℕ} (h : Lift k x p T j (a*p⁻¹*x⁻¹^m) a') :
    Pair V p⁻¹ (p*x⁻¹) (m+1) m a a' :=
  mark w (n := 1) (by simpa only [pow_one] using h)

omit r hi hb in
theorem markZero {a a' : Germ} {m : ℕ} (h : Lift k x p T j (a*x⁻¹^m) a') :
    Pair V p⁻¹ (p*x⁻¹) m m a a' := by
  simpa only [Nat.add_zero] using mark w (n := 0) (m := m) (a := a) (a' := a')
    (by simpa only [pow_zero,mul_one] using h)

theorem actual (c : ℕ → ℂ) :
    ∃ z : ℕ → Germ, (∀ i, Pair V p⁻¹ (p*x⁻¹) (band i) (count i)
      (initial c k n x p T i) (z i)) ∧
      z 1 = k⁻¹ ∧ z 4 = 1 ∧ z 5 = 1 ∧ z 6 = Y k p T ∧
      z 7 = -(Y k p T*(Y k p T+1)) ∧ z 8 = 3*Y k p T^2*(Y k p T+1) := by
  have h₀ : Lift k x p T j (T*p⁻¹*x⁻¹^0) (-j) := by rw [pow_zero,mul_one];exact .t
  have h₁ := step w r hi hb h₀
  have h₂ := step w r hi hb h₁
  have h₃ := step w r hi hb h₂
  obtain ⟨hp₁,hp₂,hp₃⟩ := radial w r hi hb
  let next (a : Germ) (m : ℕ) := relative (x-p) a+a*(Y k p T+m)
  let z : ℕ → Germ
    | 0 => k
    | 1 => k⁻¹
    | 2 => n
    | 4 => 1
    | 5 => 1
    | 6 => Y k p T
    | 7 => -(Y k p T*(Y k p T+1))
    | 8 => 3*Y k p T^2*(Y k p T+1)
    | 12 => -j
    | 13 => next (-j) 0
    | 14 => next (next (-j) 0) 1
    | 15 => next (next (next (-j) 0) 1) 2
    | _ => 0
  let out (i : ℕ) :=
    if i<16 then (if i = 3 ∨ 9 ≤ i ∧ i ≤ 11 then algebraMap ℂ Germ (c i) else z i)
    else if i<19 then 0 else algebraMap ℂ Germ (c i)
  refine ⟨out,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro l
  match l with
  | 0 => exact Pair.plain (w.pole.base (self_mem k))
  | 1 => exact Pair.plain (w.pole.base (inv_mem (self_mem k)))
  | 2 => exact Pair.plain (w.pole.base r.hm)
  | 3 => exact Pair.plain (w.pole.const (c 3))
  | 4 => exact markZero w (m := 1) (a := x) (a' := 1) (by rw [pow_one,mul_inv_cancel₀ w.pole.x_ne];exact .one)
  | 5 => exact markOne w (m := 0) (a := p) (a' := 1) (by rw [pow_zero,mul_one,mul_inv_cancel₀ w.toCone.pn];exact .one)
  | 6 => exact markOne w (m := 1) (a := D p) (a' := Y k p T) (by rwa [pow_one])
  | 7 => exact markOne w hp₂
  | 8 => exact markOne w hp₃
  | 9 => exact Pair.plain (w.pole.const (c 9))
  | 10 => exact Pair.plain (w.pole.const (c 10))
  | 11 => exact Pair.plain (w.pole.const (c 11))
  | 12 => exact markOne w h₀
  | 13 => exact markOne w h₁
  | 14 => exact markOne w h₂
  | 15 => exact markOne w h₃
  | 16 => exact (Pair.plain (w.pole.const (c 16))).raise w.toCone.c.near w.small (by decide : 0 ≤ 1) (by decide : 0 ≤ 1) (.inl (by decide))
  | 17 => exact (Pair.plain (w.pole.const (c 17))).raise w.toCone.c.near w.small (by decide : 0 ≤ 2) (by decide : 0 ≤ 2) (.inl (by decide))
  | 18 => exact (Pair.plain (w.pole.const (c 18))).raise w.toCone.c.near w.small (by decide : 0 ≤ 3) (by decide : 0 ≤ 3) (.inl (by decide))
  | l+19 =>
    have he : out (l+19) = algebraMap ℂ Germ (c (l+19)) := by simp [out]
    rw [he]
    exact Pair.plain (w.pole.const (c (l+19)))

end Stretch

end

end QS.ParticularAlg.Signed
