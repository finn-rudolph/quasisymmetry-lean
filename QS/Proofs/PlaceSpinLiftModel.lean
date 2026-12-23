module

public import QS.Proofs.PlaceSpinLiftRow
public import QS.Lib.ParticularPlaceCWeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Common normalized arclength jets. In both charts z = 1/k and
U = zY. At fast poles δ = 1, at spin poles δ = 0. Write
X = z^δ x, V = z^δ (p − x). -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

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

def W (B : Model) := weight 1 B.δ 1

def σ (B : Model) : ℕ → J
  | 0 | 1 => J.const (.c 1)
  | 4 => B.X
  | i => if i < 4 then J.const (B.param i) else
    if i < 12 then B.S.jets B.V (J.plus B.X B.V) B.δ B.δ (i-5) else
    if i < 19 then B.S.jets B.V B.U 1 B.δ (i-12) else
    if i < 25 then J.const (.c 0) else J.const (B.param i)

def row (B : Model) (D : ℤ) (P : CPoly) := B.S.row B.σ B.W D P

def ric (B : Model) :=
  let s := B.S
  let n := J.const (B.param 2)
  let q := s.mul (s.pow s.Z (2*B.δ))
    (J.plus (s.mul n (J.plus n (s.mul (J.const (.c (-1))) (s.mul n (s.pow s.Z 4)))))
      (s.mul (s.mul (J.const (.c 2)) n) (s.mul s.Z B.U)))
  J.plus (s.diff B.V B.X B.δ) (s.mul (J.const (.c (-1))) (J.plus (s.mul B.X B.X) q))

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
  U : A (k⁻¹ * Y) (J.atC a B.U)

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
  have hy : A (k⁻¹^1*Y) (J.atC a B.U) := by rw [pow_one]; exact l.U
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
    rw [show cap B.W 12 = ((1+0*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 0
  | 13 =>
    rw [show cap B.W 13 = ((1+1*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 1
  | 14 =>
    rw [show cap B.W 14 = ((1+2*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 2
  | 15 =>
    rw [show cap B.W 15 = ((1+3*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 3
  | 16 =>
    rw [show cap B.W 16 = ((1+4*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 4
  | 17 =>
    rw [show cap B.W 17 = ((1+5*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 5
  | 18 =>
    rw [show cap B.W 18 = ((1+6*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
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

theorem riccati : B.ric.d.val a = 0 := by
  have hn : A (algebraMap ℂ F (c 2)) (J.atC a (J.const (B.param 2))) := by
    rw [J.val_const,l.param 2 (by decide)]; exact l.act.const _
  have q := l.act.mul (l.act.pow l.act.param (2*B.δ))
    (l.act.add (l.act.mul hn (l.act.add hn (l.act.mul (l.act.num (-1))
      (l.act.mul hn (l.act.pow l.act.param 4)))))
      (l.act.mul (l.act.mul (l.act.num 2) hn) (l.act.mul l.act.param l.U)))
  have he := l.act.add (l.act.diff (inv_ne_zero l.motion.nk) l.dz l.speed l.V l.X)
    (l.act.mul (l.act.num (-1)) (l.act.add (l.act.mul l.X l.X) q))
  have hr : k⁻¹^(B.δ+B.δ)*h.diff x +
      ((-1 : ℤ) : F) * (k⁻¹^B.δ*x*(k⁻¹^B.δ*x) + k⁻¹^(2*B.δ) *
        (algebraMap ℂ F (c 2) * (algebraMap ℂ F (c 2) + ((-1 : ℤ) : F) *
           (algebraMap ℂ F (c 2)*k⁻¹^4)) +
         ((2 : ℤ) : F)*algebraMap ℂ F (c 2)*(k⁻¹*(k⁻¹*Y)))) = 0 := by
    rw [l.motion.tilt,two_mul B.δ,pow_add,div_eq_mul_inv,← inv_pow,← inv_pow]
    push_cast
    ring
  rw [hr] at he
  exact l.act.last he

end Fit
end
end Model
end QS.PressurePlace.LiftJet
