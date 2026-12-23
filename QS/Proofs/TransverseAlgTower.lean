module

public import QS.Proofs.TransverseAlgTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Jet recursion. The first reduction divides the large jet by p and the small one by G/p. For
the second reduction the same recursion accounts for a change of scale. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

namespace Boundary

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt Equal

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
variable {P : QS.MixedArc.Germ F} {E : R → R} {ψ : regular P →ₐ[ℝ] R}
variable {σ : Reduction ψ E}

def seq (D : F → F) (ω r a : F) : ℕ → F
  | 0 => a
  | n+1 => D (seq D ω r a n)+(r+n*ω)*seq D ω r a n

variable {D : F → F} {L B : F}

theorem seq_zero (D : F → F) (a : F) (n : ℕ) : seq D 0 0 a n = D^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seq,ih,mul_zero,zero_add,zero_mul,add_zero,Function.iterate_succ_apply']

theorem power_log (h : IsRealDeriv D) (e : L ≠ 0) (n : ℕ) :
    D (L^n) = n*(D L/L)*L^n := by
  cases n with
  | zero => simp [h.one]
  | succ n =>
    rw [h.pow,pow_succ]
    push_cast
    field_simp

theorem step (h : IsRealDeriv D) (e : L ≠ 0) (f : B ≠ 0) (a ω r : F) (n : ℕ) :
    D (a/(B*L^n))/L + ((D B/B+r)/L + n*((D L/L+ω)/L))*(a/(B*L^n)) =
      (D a+(r+n*ω)*a)/(B*L^(n+1)) := by
  rw [h.div (mul_ne_zero f (pow_ne_zero n e)),h.mul,power_log h e,pow_succ]
  field_simp
  ring

theorem reduce_seq (h : IsRealDeriv D) (e : L ≠ 0) (f : B ≠ 0)
    (cd : ∀ c, P.D c = D c/L)
    {ω r a : F} {l w b : R}
    (p : Image σ (a/B) b) (q : Image σ ((D B/B+r)/L) w)
    (t : Image σ ((D L/L+ω)/L) l) (n : ℕ) :
    Image σ (seq D ω r a n/(B*L^n)) (seq E l w b n) := by
  induction n with
  | zero => simpa only [seq,pow_zero,mul_one] using p
  | succ n ih =>
    have num : Image σ (n:F) (n:R) := by simpa only [map_natCast] using Image.real σ (n:ℝ)
    rw [seq,seq]
    refine (ih.deriv.add ((q.add (num.mul t)).mul ih)).replace ?_ rfl
    rw [cd,step h e f]

theorem reduce_degree (h : IsRealDeriv D) (e : L ≠ 0)
    (cd : ∀ c, P.D c = D c/L)
    {ω r a : F} {l w b : R}
    (p : Image σ a b) (q : Image σ (r/L) w)
    (t : Image σ ((D L/L+ω)/L) l) (n : ℕ) :
    Term σ L n (seq D ω r a n) (seq E l w b n) := by
  have r₁ : Image σ (a/1) b := by rwa [div_one]
  have r₂ : Image σ ((D 1/1+r)/L) w := by rwa [h.one,zero_div,zero_add]
  simpa only [Term,one_mul] using reduce_seq h e one_ne_zero cd r₁ r₂ t n

theorem read_jet (h : IsRealDeriv D) (e : L ≠ 0) (f : B ≠ 0)
    (cd : ∀ c, P.D c = D c/L)
    {a : F} {l w b : R}
    (p : Image σ (a/B) b) (q : Image σ (D B/B/L) w)
    (t : Image σ (D L/L/L) l) (n : ℕ) :
    Image σ (D^[n] a/(B*L^n)) (seq E l w b n) := by
  have r₁ : Image σ ((D B/B+0)/L) w := by rwa [add_zero]
  have r₂ : Image σ ((D L/L+0)/L) l := by rwa [add_zero]
  simpa only [seq_zero] using reduce_seq h e f cd p r₁ r₂ n

end Boundary

end

end QS.RankTransverse.V
