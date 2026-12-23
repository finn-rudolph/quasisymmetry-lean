module

public import QS.Proofs.TransverseInvSigned
public import QS.Proofs.TransverseInvParams
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scaled signed jets. Here H has order θ, E = 1/p, U = H p and V = p(p-I T). In particular the
small component is normalized by its actual value, even when the spin has a zero. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

structure Frame (R : Type*) where
  E : R
  U : R
  Z : R
  V : R
  I : R
  P : ℕ → R
  B : ℕ → R
  T : ℕ → R

def Frame.map {R S : Type*} [CommRing R] [CommRing S] (f : Frame R) (φ : R →+* S) : Frame S :=
  ⟨φ f.E,φ f.U,φ f.Z,φ f.V,φ f.I,fun i => φ (f.P i),fun i => φ (f.B i),fun i => φ (f.T i)⟩

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F]
variable {z : Jet F} {o : F → ℚ} {J u I H : F} {θ σ : ℚ}

def Jet.frame (z : Jet F) (I H : F) : Frame F where
  E := z.p⁻¹
  U := H*z.p
  Z := z.p⁻¹*z.X
  V := z.p*z.minus I
  I := I
  P := z.jet H z.p
  B := z.jet H (z.minus I)
  T := fun i => z.p⁻¹*H^i*z.D^[i] z.T

theorem Flow.minus_iter (h : Flow z) (j : I^2 = -1) (i : ℕ) :
    z.D^[i] (z.minus I) = z.D^[i] z.p - I*z.D^[i] z.T := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply',ih,h.der.sub,h.der.mul,
      h.der.deriv_eq_zero_of_sq_eq_neg_one j,zero_mul,zero_add]

theorem Signed.T (w : Signed z o J I) (h : Flow z) (H : F) (i : ℕ) :
    let f := z.frame I H
    f.T i = -f.I*(f.P i - f.E^2*f.V*f.B i) := by
  have p := w.p
  have b := w.b
  dsimp only [Jet.frame,Jet.jet]
  field_simp
  rw [h.minus_iter w.imag]
  linear_combination (H^i*z.D^[i] z.T)*w.imag

theorem Jet.EU (z : Jet F) (p : z.p ≠ 0) (I H : F) :
    (z.frame I H).E * (z.frame I H).U = H := by
  dsimp only [Jet.frame]
  rw [mul_left_comm,inv_mul_cancel₀ p,mul_one]

theorem Signed.orderV (w : Signed z o J I) (v : Over o) (H : F) :
    o (z.frame I H).V = o z.G := by
  dsimp only [Jet.frame]
  rw [v.mul _ _ w.p w.b,w.minus v]
  ring

theorem Signed.norm_eq (w : Signed z o J I) (H : F) :
    let f := z.frame I H
    f.V*(2-f.E^2*f.V) = z.G := by
  dsimp only [Jet.frame]
  rw [← z.split_G w.imag]
  have p := w.p
  rw [Jet.minus,Jet.plus]
  field_simp
  ring

end

end QS.RankTransverse.V
