module

public import QS.Proofs.PlaceMixtureBoundUse
public import QS.Proofs.PlaceMixtureSequence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The half-speed test in variables Z,L,B,N,F,j⁻¹c₂₁. The next three pairs
are n,j and a numeric denominator with their respective inverses.
The remaining slots follow Bounded.pack, shifted by twelve, with
powers of n absorbed into the unknowns to make N = n⁴ the only
nonconstant unit needed by the linear substitutions. -/

@[expose] public section

namespace QS.PressurePlace.Pole.HalfSeries

open Cert Formula Face LiftJet Line Taylor.Bounded

noncomputable section

inductive Partner where
  | fast | left | right
  deriving DecidableEq

namespace Partner

def den : Partner → ℤ
  | .fast => 12
  | .left => 972
  | .right => 2377863444

def frac (b : Partner) (k d : ℤ) := sc (k*(b.den / d)) (x 10)

def B : Partner → Formula
  | .fast => mul (subF (x 2) (x 3)) (fast.frac 1 2)
  | _ => x 2

def d : Partner → Formula
  | .fast => c 7
  | .left => left.frac (-8) 9
  | .right => right.frac 5064 583

def W : Partner → Formula
  | .fast => fast.frac (-35) 3
  | .left => left.frac (-40) 27
  | .right => right.frac (-8380520) 339889

def H : Partner → Formula
  | .fast => fast.frac (-13) 3
  | .left => left.frac (-131) 108
  | .right => right.frac (-14148617) 1359556

def C : Partner → Formula
  | .fast => fast.frac (-25) 2
  | .left => add (left.frac 22205 972) (mul (left.frac (-56) 9) (x 1))
  | .right => add (right.frac (-123744457415) 792621148) (mul (right.frac (-17304) 583) (x 1))

def c12 (b : Partner) := mul (subF b.C (sc 3 b.B)) (b.frac 1 4)

def param (b : Partner) : ℕ → Formula
  | 2 => x 6
  | 3 => x 7
  | 25 | 27 => b.B
  | 26 => c 0
  | 28 => add b.c12 (b.frac 1 12)
  | 29 | 31 => mul (x 8) (x 5)
  | 30 => b.c12
  | 32 => mul b.H (x 6)
  | 34 => mul b.H (x 7)
  | 35 => mul b.W (x 7)
  | 36 => mul (x 4) (x 7)
  | 37 => subF (subF (c 2) (sc 2 b.B)) b.d
  | i => x (12 + 4*i)

def tag (b : Partner) (i : ℕ) :=
  if i%4 = 0 then b.param (i/4) else
  if i = 1 then mul (x 8) (x 6) else
  if i = 2 then mul (mul (x 8) (x 6)) (b.frac (-1) 2) else
  if i = 3 then mul (x 0) (x 7) else
  let factor := if i%4 = 3 then x 7 else mul (x 8) (x 6)
  mul (mul factor (power (x 7) (i/4))) (x (12+i))

def law (b : Partner) (p : PressureProfiles) (L : ℂ) : Prop :=
  match b with
  | .fast => FastCase (dCoef p) (Hcoef p) (Wcoef p) (starCoef p)
  | .left => Left (dCoef p) (Hcoef p) (Wcoef p) (starCoef p) L
  | .right => Right (dCoef p) (Hcoef p) (Wcoef p) (starCoef p) L

def env (b : Partner) (e : ℕ → ℂ) (j t L : ℂ) (s : Series) : ℕ → ℂ
  | 0 => e 2*t
  | 1 => L
  | 2 => if b = .fast then 2*e 25+e 2^4 else e 25
  | 3 => e 2^4
  | 4 => e 2*e 36
  | 5 => j⁻¹*e 29
  | 6 => e 2
  | 7 => e 3
  | 8 => j
  | 9 => j⁻¹
  | 10 => (b.den:ℂ)⁻¹
  | 11 => b.den
  | i+12 =>
    if i%4 = 0 then e (i/4) else
    (if i%4 = 3 then e 2 else j⁻¹*e 3) * e 2^(i/4) * pack e s i

structure Match (b : Partner) (u e : ℕ → ℂ) : Prop where
  B : b.B.val u = e 25
  d : b.d.val u = 2-4*e 25+2*e 27-e 37
  W : b.W.val u = e 2*e 35
  H : b.H.val u = e 32/e 2
  C : b.C.val u = 3*e 25+4*e 30

variable {b : Partner} {e : ℕ → ℂ} {j t L : ℂ} {s : Series} {p : PressureProfiles}

theorem matched (h : Jet p e j t s) (hL : b.law p L) : b.Match (b.env e j t L s) e := by
  have hd := h.d
  have hW := h.W
  have hH := h.H
  have hC := h.C
  cases b <;> obtain ⟨hd',hH',hW',hC'⟩ := hL <;>
    constructor <;> norm_num [B,d,W,H,C,val_subF,val_sc,frac,den,val,env,
      hd,hW,hH,hC,hd',hH',hW',hC'] <;> ring

theorem denom (b : Partner) : (b.den:ℂ) ≠ 0 := by cases b <;> norm_num [den]

theorem val_frac (b : Partner) (u : ℕ → ℂ)
    (hu : u 10 = (b.den:ℂ)⁻¹) :
    (b.frac (-1) 2).val u = -1/2 ∧ (b.frac 1 4).val u = 1/4 ∧
    (b.frac 1 12).val u = 1/12 := by
  cases b <;> norm_num [frac,val_sc,val,hu,den]

theorem env_tail (b : Partner) (e : ℕ → ℂ) (j t L : ℂ) (s : Series) (i : ℕ) :
    b.env e j t L s (12+i) = if i%4 = 0 then e (i/4) else
    (if i%4 = 3 then e 2 else j⁻¹*e 3) * e 2^(i/4) * pack e s i := by
  rw [Nat.add_comm,env]

theorem param_ok (h : Jet p e j t s) (hL : b.law p L) (i : ℕ) :
    (b.param i).val (b.env e j t L s) = e i := by
  have m := matched h hL
  have hj : j ≠ 0 := by intro hh; have := h.hj; rw [hh] at this; norm_num at this
  have hn := left_ne_zero_of_mul_eq_one h.inv
  have hh := val_frac b (b.env e j t L s) rfl
  have hc : b.c12.val (b.env e j t L s) = e 30 := by
    rw [c12,val,val_subF,val_sc,m.C,m.B,hh.2.1]; push_cast; ring
  unfold param
  split
  all_goals first
    | exact m.B
    | rfl
    | (rw [val,env_tail]; simp [Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide : 0 < 4)]; done)
    | simp only [val_subF,val_sc,val,m.B,m.d,m.W,m.H,h.hb,h.gap,h.slot,h.c03,hc,
          hh.2.2,env,mul_assoc,mul_inv_cancel_left₀ hj]
  all_goals first
    | exact div_mul_cancel₀ _ hn
    | linear_combination -h.c30
    | linear_combination e 35*h.inv
    | linear_combination e 36*h.inv
    | (field_simp; linear_combination -e 32*e 3*h.inv)
    | ring

theorem tag_ok (h : Jet p e j t s) (hL : b.law p L) :
    (fun i => (b.tag i).val (b.env e j t L s)) = pack e s := by
  have hj : j ≠ 0 := by intro hh; have := h.hj; rw [hh] at this; norm_num at this
  have hn := left_ne_zero_of_mul_eq_one h.inv
  have hi : e 3 = (e 2)⁻¹ := by rw [← mul_right_inj' hn,h.inv,mul_inv_cancel₀ hn]
  funext i
  simp only [tag]
  split
  · rename_i h₀
    rw [param_ok h hL,pack,ite_eq_left h₀]
  split
  · subst i; norm_num [val,env,pack,h.head,init]
  split
  · subst i
    rw [val,(val_frac b (b.env e j t L s) rfl).1]
    norm_num [val,env,pack,h.head,init]; ring
  split
  · subst i
    norm_num [val,env,pack,h.head,init,hi]
    field_simp
  rename_i h₀ _ _ _
  simp only [val,val_power,env_tail,ite_eq_right h₀]
  split <;> simp only [val,env,hi,inv_pow] <;> field_simp

end Partner
end
end QS.PressurePlace.Pole.HalfSeries
