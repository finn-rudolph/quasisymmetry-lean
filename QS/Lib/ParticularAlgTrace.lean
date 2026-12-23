module

public import QS.Lib.ParticularAlgVertical
public import QS.Lib.ParticularAlgMarked
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.EndPoint

open Speed Tilt LaurentSeries

noncomputable section

variable {k n x p T i b pp d f H : Germ} {V : ValuationSubring Germ}

variable {R : Type} [CommRing R] [Algebra ℂ R] {j : Germ}
  (r : Forced k n x p T i b pp d f H)

variable {q : Collapse (localRing k x p T) V (relative x) R}
  (hc : Image q x⁻¹ 0)

def lambda (k n T x : Germ) := 1 + W k n T*x⁻¹^2

include r in
theorem inv_rate (hx : x ≠ 0) (m : ℕ) :
    relative x (x⁻¹^m) = -(m:Germ)*x⁻¹^m*lambda k n T x := by
  have he : relative x x⁻¹ = -x⁻¹*lambda k n T x := by
    rw [Derivation.leibniz_inv, smul_eq_mul,relative_apply, r.DX, lambda]
    field_simp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, he, ih, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
    ring

include r hc in
theorem mark_step {a : R} {u : Germ} {m : ℕ} (hx : x ≠ 0) (h : Marked q x m u a) :
    Marked q x (m+1) (derivative ℂ u) (q.δ a + m*a) := by
  have hl := (Image.one q).add ((q.read (Wmem r)).mul (hc.pow 2))
  rw [show (0:R)^2 = 0 from by simp, mul_zero, add_zero] at hl
  have hm : Image q (m:Germ) (m:R) := by
    simpa only [map_natCast] using Image.scalar q (m:ℂ)
  have hh := (Image.diff h).add ((hm.mul h).mul hl)
  rw [mul_one] at hh
  change Image q (relative x (u*x⁻¹^m) + m*(u*x⁻¹^m)*lambda k n T x) _ at hh
  rw [Derivation.leibniz,inv_rate r hx,smul_eq_mul,smul_eq_mul,relative_apply,div_eq_mul_inv,
    show u*(-(m:Germ)*x⁻¹^m*lambda k n T x) + x⁻¹^m*(derivative ℂ u*x⁻¹) +
      m*(u*x⁻¹^m)*lambda k n T x = derivative ℂ u*x⁻¹^(m+1) by ring] at hh
  exact hh

def second (D : Derivation ℂ R R) (a : R) := D (D a) + D a
def third (D : Derivation ℂ R R) (a : R) := D (second D a) + 2*second D a

def trace (D : Derivation ℂ R R) (c : ℕ → ℂ) (k y n p T : R) : ℕ → R
  | 0 => k
  | 1 => y
  | 2 => n
  | 4 => 1
  | 5 => p
  | 6 => D p
  | 7 => second D p
  | 8 => third D p
  | 12 => T
  | 13 => D T
  | 14 => second D T
  | 15 => third D T
  | i => algebraMap ℂ R (c i)

include r hc in
theorem mark_input (hx : x ≠ 0) (c : ℕ → ℂ) {K Y N P U : R}
    (hk : Image q k K) (hy : Image q k⁻¹ Y) (hn : Image q n N)
    (hp : Image q p P) (ht : Image q T U) :
    ∀ l, Marked q x (Symbols.weight l) (initial c k n x p T l) (trace q.δ c K Y N P U l) := by
  have hx' : Marked q x 1 x 1 := by
    rw [Marked,pow_one,mul_inv_cancel₀ hx]
    exact Image.one q
  have hm {u : Germ} {a : R} (h : Image q u a) :
      Marked q x 1 (derivative ℂ u) (q.δ a) ∧
      Marked q x 2 (derivative ℂ (derivative ℂ u)) (second q.δ a) ∧
      Marked q x 3 (derivative ℂ (derivative ℂ (derivative ℂ u))) (third q.δ a) := by
    have h₁ := mark_step r hc hx (Marked.plain h)
    rw [Nat.cast_zero,zero_mul,add_zero] at h₁
    have h₂ := mark_step r hc hx h₁
    rw [Nat.cast_one,one_mul] at h₂
    have h₃ := mark_step r hc hx h₂
    rw [show ((0+1+1:ℕ) : R) = 2 by norm_num] at h₃
    exact ⟨h₁,h₂,h₃⟩
  have hp' := hm hp
  have ht' := hm ht
  intro l
  match l with
  | 0 => exact .plain hk
  | 1 => exact .plain hy
  | 2 => exact .plain hn
  | 3 => exact .plain (Image.scalar _ _)
  | 4 => exact hx'
  | 5 => exact .plain hp
  | 6 => exact hp'.1
  | 7 => exact hp'.2.1
  | 8 => exact hp'.2.2
  | 9 => exact .plain (Image.scalar _ _)
  | 10 => exact .plain (Image.scalar _ _)
  | 11 => exact .plain (Image.scalar _ _)
  | 12 => exact .plain ht
  | 13 => exact ht'.1
  | 14 => exact ht'.2.1
  | 15 => exact ht'.2.2
  | l+16 => exact .plain (Image.scalar _ _)

end

end QS.ParticularAlg.EndPoint
