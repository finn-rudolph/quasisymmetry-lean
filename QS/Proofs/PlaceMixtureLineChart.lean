module

public import QS.Proofs.PlaceMixtureLineSeries
public import QS.Proofs.PlaceMixtureK
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scale the unknowns in the linear-tilt series of K.
Write W,b₂₀,Z,N,F,c₂₁/n² in slots 0 to 5. Slot 2 is needed only
at the negative square and stands for n A⁴ times the fifth spin
coefficient in 1/k. The three pairs n,A,1/den and their reciprocals
follow. The simultaneous tilt and spin limit is not used. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Mix

open Cert Formula Face Rows Pole
open Taylor.Bounded (Series pack)

noncomputable section

inductive Slope where
  | left | right
  deriving DecidableEq

namespace Slope

def den : Slope → ℤ
  | .left => 23328
  | .right => 180994971168

def frac (b : Slope) (k d : ℤ) := sc (k*(b.den / d)) (x 10)

def top : Slope → ℤ
  | .left => -1
  | .right => 5

def bot : Slope → ℤ
  | .left => 9
  | .right => 583

def E : Slope → Formula
  | .left => left.frac (-71) 108
  | .right => right.frac 983 6996

def d : Slope → Formula
  | .left => left.frac (-8) 9
  | .right => right.frac 5064 583

def H : Slope → Formula
  | .left => left.frac 71 7776
  | .right => right.frac (-262729561) 32629344

def C : Slope → Formula
  | .left => subF (left.frac 63893 23328) (x 0)
  | .right => subF (right.frac (-6385497130867) 180994971168) (x 0)

def gap : Slope → Formula
  | .left => left.frac 1051 2592
  | .right => right.frac 14292977 32629344

def c12 (b : Slope) := mul (subF b.C (sc 3 (x 1))) (b.frac 1 4)

def guard := add (sc 194965423488 (x 0)) (c 362101695761)

def size : Slope → Formula
  | .left => add (sc 402361344 (x 3)) (sc 67 (add (sc 333312 (x 0)) (c 8777)))
  | .right => add (sc 1129917517852406580844382015488 (x 3))
      (sc 65 (mul guard (add (sc 15388851992032640 (x 0)) (c 92323091735843783))))

def param (b : Slope) : ℕ → Formula
  | 2 => x 6
  | 3 => x 7
  | 25 => x 1
  | 26 => c 0
  | 27 => add (x 1) b.E
  | 28 => add b.c12 b.gap
  | 29 | 31 => mul (sqF (x 6)) (x 5)
  | 30 => b.c12
  | 32 => mul b.H (x 6)
  | 34 => mul b.H (x 7)
  | 35 => mul (x 0) (x 7)
  | 36 => mul (x 4) (x 7)
  | 37 => subF (add (subF (c 2) (sc 2 (x 1))) (sc 2 b.E)) b.d
  | i => x (12 + 4*i)

def tag (b : Slope) (i : ℕ) :=
  if i%4 = 0 then b.param (i/4) else
  if i = 1 ∨ i = 2 then x 8 else
  if i = 3 then c 0 else
  if b = .left ∧ i = 23 then mul (mul (power (x 9) 4) (x 7)) (x 2) else
  mul (mul (x 8) (power (mul (x 7) (x 9)) (i/4))) (x (12+i))

def env (b : Slope) (e : ℕ → ℂ) (A : ℂ) (s : Series) : ℕ → ℂ
  | 0 => e 2*e 35
  | 1 => e 25
  | 2 => e 2*A^4*(s 5).U
  | 3 => e 2^4
  | 4 => e 2*e 36
  | 5 => e 3^2*e 29
  | 6 => e 2
  | 7 => e 3
  | 8 => A
  | 9 => A⁻¹
  | 10 => (b.den:ℂ)⁻¹
  | 11 => b.den
  | i+12 =>
    if i%4 = 0 then e (i/4) else A⁻¹ * (e 2 * A)^(i/4) * pack e s i

structure Given (b : Slope) (e : ℕ → ℂ) (A : ℂ) (s : Series) : Prop where
  inv : e 2*e 3 = 1
  na : A ≠ 0
  sq : A^2*b.bot = b.top
  slot : e 34 = e 32*(e 3)^2
  hb : e 26 = 0
  c03 : e 31 = e 29
  E : b.E.val (b.env e A s) = e 27-e 25
  d : b.d.val (b.env e A s) = 2-4*e 25+2*e 27-e 37
  H : b.H.val (b.env e A s) = e 32/e 2
  C : b.C.val (b.env e A s) = 3*e 25+4*e 30
  gap : b.gap.val (b.env e A s) = e 28-e 30
  size : b.size.val (b.env e A s) = 0
  head : s 0 = ⟨A,A,0⟩
  rows : Solves e s 8

variable {b : Slope} {e : ℕ → ℂ} {A : ℂ} {s : Series}

theorem denom (b : Slope) : (b.den:ℂ) ≠ 0 := by cases b <;> norm_num [den]

theorem env_tail (b : Slope) (e : ℕ → ℂ) (A : ℂ) (s : Series) (i : ℕ) :
    b.env e A s (12+i) = if i%4 = 0 then e (i/4) else A⁻¹ * (e 2 * A)^(i/4) * pack e s i := by
  rw [Nat.add_comm,env]

theorem Given.param_ok (h : b.Given e A s) (i : ℕ) :
    (b.param i).val (b.env e A s) = e i := by
  have hn := left_ne_zero_of_mul_eq_one h.inv
  have hi : e 3 = (e 2)⁻¹ := by rw [← mul_right_inj' hn,h.inv,mul_inv_cancel₀ hn]
  have h4 : (b.frac 1 4).val (b.env e A s) = 1/4 := by
    cases b <;> norm_num [frac,val_sc,val,env,den]
  have hc : b.c12.val (b.env e A s) = e 30 := by
    rw [c12,val,val_subF,val_sc,h.C,h4]; norm_num [val,env]; ring
  unfold param
  split
  all_goals first
    | rfl
    | (rw [val,env_tail]; simp [Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide : 0 < 4)])
    | simp only [val_subF,val_sc,val_sqF,val,h.d,h.E,h.H,h.hb,h.slot,h.c03,hc,h.gap,env,hi]
  all_goals try field_simp
  all_goals ring

theorem Given.tag_ok (h : b.Given e A s) :
    (fun i => (b.tag i).val (b.env e A s)) = pack e s := by
  have ha := h.na
  have hn := left_ne_zero_of_mul_eq_one h.inv
  have hi : e 3 = (e 2)⁻¹ := by rw [← mul_right_inj' hn,h.inv,mul_inv_cancel₀ hn]
  funext i
  simp only [tag]
  split
  · rename_i h₀
    rw [h.param_ok,pack,ite_eq_left h₀]
  split
  · rename_i h₀
    rcases h₀ with rfl|rfl <;> norm_num [val,env,pack,h.head]
  split
  · subst i; norm_num [val,env,pack,h.head]
  split
  · rename_i h₀
    obtain ⟨_,rfl⟩ := h₀
    norm_num [val,val_power,env,pack,hi]
    field_simp
  rename_i h₀ _ _ _
  simp only [val,val_power,env_tail,ite_eq_right h₀]
  simp only [env,hi,mul_pow,inv_pow]
  field_simp

end Slope
end
end QS.PressurePlace.LiftJet.Line.Mix
