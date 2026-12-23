module

public import QS.Proofs.PlaceSpinLiftModel
public import QS.Lib.ParticularPlaceCWeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The transfer in PlaceSpinLiftModel with Y of weight zero.
This saves an entire order at a fast pole. In particular it makes
the fourth C equation accessible with the same four columns. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Low

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

structure Model where
  S : Spec
  X : J
  V : J
  U : J
  δ : ℕ
  param : ℕ → Formula

namespace Model

noncomputable section

def W (B : Model) := weight 1 B.δ 0

def σ (B : Model) : ℕ → J
  | 0 | 1 => J.const (.c 1)
  | 4 => B.X
  | i => if i < 4 then J.const (B.param i) else
    if i < 12 then B.S.jets B.V (J.plus B.X B.V) B.δ B.δ (i-5) else
    if i < 19 then B.S.jets B.V B.U 0 B.δ (i-12) else
    if i < 25 then J.const (.c 0) else J.const (B.param i)

def row (B : Model) (D : ℤ) (P : CPoly) := B.S.row B.σ B.W D P

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w f : F} {h : Curve F k} {a c : ℕ → ℂ}
  {B : Model} {A : F → Four ℂ → Prop}

structure Fit (h : Curve F k) (x p Y : F) (B : Model) (a c : ℕ → ℂ)
    (A : F → Four ℂ → Prop) : Prop where
  motion : Motion h (c 2) x p Y
  act : Spec.Action h k⁻¹ B.S a A
  short : Spec.Short k⁻¹ A
  param : ∀ i, (i = 2 ∨ i = 3 ∨ 25 ≤ i) → (B.param i).val a = c i
  X : A (k⁻¹ ^ B.δ * x) (J.atC a B.X)
  V : A (k⁻¹ ^ B.δ * (p-x)) (J.atC a B.V)
  U : A Y (J.atC a B.U)

namespace Fit

variable (l : Fit h x p Y B a c A)
include l

theorem dz : h.diff k⁻¹ = -(p-x)*k⁻¹ := by
  rw [h.diff_inv k l.motion.nk,l.motion.speed,mul_div_cancel_left₀ _ l.motion.nk]

theorem speed : p-x ≠ 0 := by
  intro he
  exact h.diff_k_ne (by rw [l.motion.speed,he,mul_zero])

theorem deriv {g : F} {j : ℕ} {G : J} (hg : A (k⁻¹^j*g) (J.atC a G)) (i : ℕ) :
    A (k⁻¹^(j+i*B.δ) * h.diff^[i] g) (J.atC a (B.S.jets B.V G j B.δ i)) := by
  induction i with
  | zero => simpa [Spec.jets] using hg
  | succ i ih =>
    rw [Spec.jets,Function.iterate_succ_apply',Nat.succ_mul,← add_assoc]
    exact l.act.diff (inv_ne_zero l.motion.nk) l.dz l.speed l.V ih

theorem inputs (i : ℕ) :
    A (k⁻¹ ^ cap B.W i * jet h x p Y c i) (J.atC a (B.σ i)) := by
  have hp := l.act.add l.X l.V
  rw [← mul_add, add_sub_cancel] at hp
  have hy : A (k⁻¹^0*Y) (J.atC a B.U) := by rw [pow_zero,one_mul]; exact l.U
  have hc (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) : A (algebraMap ℂ F (c i)) (J.atC a (J.const (B.param i))) := by
    rw [J.val_const,l.param i hi]; exact l.act.const _
  have hone : A 1 (J.atC a (J.const (.c 1))) := by simpa using l.act.num 1
  have hz : A 0 (J.atC a (J.const (.c 0))) := by simpa using l.act.num 0
  match i with
  | 0 => simpa [cap,W,weight,jet,σ,l.motion.nk] using hone
  | 1 => simpa [cap,W,weight,jet,σ,l.motion.nk] using hone
  | 2 => simpa [cap,W,weight,jet,σ] using hc 2 (by decide)
  | 3 => simpa [cap,W,weight,jet,σ] using hc 3 (by decide)
  | 4 => simpa [cap,W,weight,jet,σ] using l.X
  | 5 =>
    rw [show cap B.W 5 = ((B.δ+0*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hp 0
  | 6 =>
    rw [show cap B.W 6 = ((B.δ+1*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hp 1
  | 7 =>
    rw [show cap B.W 7 = ((B.δ+2*B.δ : ℕ) : ℤ) by simp [cap,W,weight]; ring, zpow_natCast]
    exact l.deriv hp 2
  | 8 =>
    rw [show cap B.W 8 = ((B.δ+3*B.δ : ℕ) : ℤ) by simp [cap,W,weight]; ring, zpow_natCast]
    exact l.deriv hp 3
  | 9 =>
    rw [show cap B.W 9 = ((B.δ+4*B.δ : ℕ) : ℤ) by simp [cap,W,weight]; ring, zpow_natCast]
    exact l.deriv hp 4
  | 10 =>
    rw [show cap B.W 10 = ((B.δ+5*B.δ : ℕ) : ℤ) by simp [cap,W,weight]; ring, zpow_natCast]
    exact l.deriv hp 5
  | 11 =>
    rw [show cap B.W 11 = ((B.δ+6*B.δ : ℕ) : ℤ) by simp [cap,W,weight]; ring, zpow_natCast]
    exact l.deriv hp 6
  | 12 =>
    rw [show cap B.W 12 = ((0+0*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 0
  | 13 =>
    rw [show cap B.W 13 = ((0+1*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 1
  | 14 =>
    rw [show cap B.W 14 = ((0+2*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 2
  | 15 =>
    rw [show cap B.W 15 = ((0+3*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 3
  | 16 =>
    rw [show cap B.W 16 = ((0+4*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 4
  | 17 =>
    rw [show cap B.W 17 = ((0+5*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 5
  | 18 =>
    rw [show cap B.W 18 = ((0+6*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 6
  | 19 | 20 | 21 | 22 | 23 | 24 => simpa [cap,W,weight,jet,σ] using hz
  | i + 25 =>
    have h1 : ¬ i+25 < 19 := by omega
    have h2 : ¬ i+25 < 25 := by omega
    have h3 : ¬ i+25 < 12 := by omega
    have h4 : ¬ i+25 < 4 := by omega
    simp only [cap,h1,↓reduceIte,zpow_zero,one_mul]
    change A (algebraMap ℂ F (c (i+25))) (J.atC a (B.σ (i+25)))
    rw [σ, ite_eq_right h4, ite_eq_right h3, ite_eq_right h1, ite_eq_right h2] <;> try omega
    exact hc _ (by omega)

theorem vanish {P : CPoly} {D : ℤ}
    (hg : Spec.goodRow B.W D P = true) (he : eval (jet h x p Y c) P = 0) :
    (B.row D P).val a = 0 :=
  l.act.vanish (inv_ne_zero l.motion.nk) l.short l.inputs hg he

end Fit
end
end Model
end QS.PressurePlace.LiftJet.Low
