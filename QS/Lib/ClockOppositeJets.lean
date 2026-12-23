module

public import QS.Lib.ClockOppositeSource
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At rate two the derivative of a speed jet uses multiplier 2,
and the next spin jet uses multiplier 1. Both keep the next log
derivative. We only assume the kernel condition one log level up
when presenting the inputs to Resonance.Levels.compare. -/

@[expose] public section

namespace QS.ClockExclusion.Opposite

open Site Site.Fibre Site.Fibre.Watch Support Column
open Expansion (World entry entry_add)
open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {i k : ℕ} {n : ℤ} {s : Probe i n} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] [CharZero M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}

/-- Actual log derivatives at one of the two Z degrees. -/
def values (c : Chart a) (i : ℕ) := coeffs c i (2*a.b)

structure Jets (T : M) (δ : ℕ → ℕ → M) : Prop where
  square : T^2 = -1
  tilt : ∀ k, δ (k+1) 4 = 0
  du : ∀ k, δ k 6 = 2*δ k 5 + δ (k+1) 5
  ddu : ∀ k, δ k 7 = 2*δ k 6 + δ (k+1) 6
  v : ∀ k, δ k 13 = δ k 12 + δ (k+1) 12 + T*(δ k 5 - δ k 4)
  w : ∀ k, δ k 14 = δ k 13 + δ (k+1) 13 + -T*(δ k 5 - δ k 4)
  z : ∀ k, δ k 15 = δ k 14 + δ (k+1) 14 + T*(δ k 5 - δ k 4)

theorem Full.jets (h : Full c ep) (hi : i ≤ a.e) :
    Jets (incl a ep.spin) (values c i) := by
  have hl := (h.low hi).lead
  have hd := hl.act hl.v
  rw [show c.D (c.y 5) = c.y 6 from c.equations.speed 0 (by decide)] at hd
  have hf : Support.freq a (incl a ep.speed) i (2*a.b) = 2 := by
    have hb : (a.b:M) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
    simp [Support.freq,h.R,hb]
  refine ⟨h.G,h.tilt hi,?_,?_,?_,?_,?_⟩
  · intro k
    have hr := hl.read hl.v k
    rw [hf,show c.D (c.y 5) = c.y 6 from c.equations.speed 0 (by decide)] at hr
    exact hr
  · intro k
    have hr := hl.read hd k
    rw [hf,show c.D (c.y 6) = c.y 7 from c.equations.speed 1 (by decide)] at hr
    exact hr
  · intro k
    have hr := hl.spin_read hl.spin k
    rw [hf,← c.equations.spin 0 (by decide),h.R,show (2:M)-1=1 by ring,one_mul] at hr
    exact hr
  · intro k
    have hr := hl.spin_read hl.jet₁ k
    rw [hf,← c.equations.spin 1 (by decide),h.R,show (2:M)-1=1 by ring,one_mul,neg_one_mul] at hr
    exact hr
  intro k
  have hr := hl.spin_read hl.jet₂ k
  rw [hf,← c.equations.spin 2 (by decide),h.R,show (2:M)-1=1 by ring,one_mul,one_pow,one_mul] at hr
  exact hr

/-- Here l is one third of the next derivative of T times the
absolute variation. The two tilt terms cancel in the even spin jet. -/
structure Level (T : M) (y : ℕ → M) (l : M) : Prop where
  du : y 6 = 2*y 5 + 2*l
  ddu : y 7 = 4*y 5 + 8*l
  spin : y 12 = T*(-(T*y 12))
  v : y 13 = T*(y 5 - y 4 - T*y 12 - 3*l)
  w : y 14 = T*(-(T*y 12) - 4*l)
  z : y 15 = T*(y 5 - y 4 - T*y 12 - 7*l)

variable {T : M} {δ : ℕ → ℕ → M}

theorem Jets.level (h : Jets T δ) (k : ℕ)
    (tail : ∀ j > k+1, δ j 5 = 0 ∧ T*δ j 12 = 0)
    (next : δ (k+1) 5 = 2*(T*δ (k+1) 12)/3) :
    Level T (δ k) (T*δ (k+1) 12/3) := by
  have hs (j : ℕ) : δ j 12 = T*(-(T*δ j 12)) := by
    rw [mul_neg,← mul_assoc,← sq,h.square,neg_one_mul,neg_neg]
  have h₂ := tail (k+1+1) (by omega)
  have h₃ := tail (k+1+1+1) (by omega)
  have hx : δ (k+1+1) 12 = 0 := by rw [hs _,h₂.2,neg_zero,mul_zero]
  have hy : δ (k+1+1+1) 12 = 0 := by rw [hs _,h₃.2,neg_zero,mul_zero]
  refine ⟨?_,?_,hs k,?_,?_,?_⟩
  · rw [h.du,next];ring
  · rw [h.ddu,h.du,h.du,h₂.1,next];ring
  all_goals simp only [h.z,h.w,h.v,h.tilt,h₂.1,hx,hy,next]
  · linear_combination (δ k 12 + δ (k+1) 12)*h.square
  · linear_combination (δ k 12 + 2*δ (k+1) 12)*h.square
  linear_combination (δ k 12 + 3*δ (k+1) 12)*h.square

end
end QS.ClockExclusion.Opposite
