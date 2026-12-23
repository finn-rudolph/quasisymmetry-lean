module

public import QS.Lib.IndependentClockExclusionOrders
public import QS.Lib.IndependentClockExclusionWeight
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Eliminate nY/k² using Riccati in both leading forms. This avoids
splitting into the three possible relative orders of x and D log k
before bounding spin. -/

public section

namespace QS.ClockExclusion

open ActiveClock MomentField

variable {K : Type*} [Field K] [CharZero K] {o : K → ℚ} {a b : ℚ}
  {x P w h j : K}

theorem balance (ho : IsOrder o) (hr : ∀ q : ℚ, (q:K) ≠ 0 → o (q:K) = 0)
    (hs : Scale o x P a) (hb : Weight.Range a b)
    (hh : OrdGe o h (-a))
    (h₁ : Higher o (h - (b:K)*P) (-a))
    (h₂ : Higher o (j - ((b:K)+a)*P*h) (-(2*a)))
    (hx : Higher o (x^2 + 2*w - (a:K)*P*x) (-(2*a)))
    (hq : Higher o (-4*x*(P+x) - 4*x*h - 16*(P+x)*h + 8*j + 8*h^2 - 12*w) (-(2*a)))
    (hc : Higher o (10*w + 5*x^2 + 13*x*h) (-(2*a))) :
    False := by
  have scalar (q : ℚ) : OrdGe o (q:K) 0 :=
    or_iff_not_imp_left.mpr fun he => (hr _ he).ge
  have nat (m : ℕ) : OrdGe o (m:K) 0 := by simpa using scalar m
  have left {r : ℚ} {f g : K} (hf : Higher o f r) (hg : OrdGe o g 0) :
      Higher o (g*f) r := by rw [mul_comm]; simpa only [add_zero] using hf.mul_ge ho hg
  have mult {f g : K} (hf : OrdGe o f 0) (hg : OrdGe o g (-a)) :
      OrdGe o (f*g) (-a) := by simpa only [zero_add] using ho.ge_mul hf hg
  have num (m : ℕ) [m.AtLeastTwo] : OrdGe o (OfNat.ofNat m:K) 0 := nat m
  have small {f : K} (hf : OrdGe o f (-a)) :
      Higher o (f*(h-(b:K)*P)) (-(2*a)) := by
    rw [mul_comm]
    exact (h₁.mul_ge ho hf).mono (by linarith)
  have mix : Higher o (x*P) (-(2*a)) := by
    have hp : (0:ℚ) < 5*a+13*b := by linarith [hs.pos,hb.heavy]
    have hn : (5:K)*a+13*b ≠ 0 := by exact_mod_cast hp.ne'
    have hu : o ((5:K)*a+13*b) = 0 := by
      have e := hr (5*a+13*b) (by exact_mod_cast hp.ne')
      push_cast at e
      exact e
    apply Higher.cancel ho hn hu
    convert (hc.sub ho (left hx (num 5))).sub ho (left (small hs.tilt) (num 13)) using 1
    ring
  have hp : (0:ℚ) < 8*b*(a+2*b-2) :=
    mul_pos (mul_pos (by decide) (by linarith [hb.heavy])) (by linarith [hb.heavy,hs.pos])
  have hn : (8:K)*b*(a+2*b-2) ≠ 0 := by exact_mod_cast hp.ne'
  have hu : o ((8:K)*b*(a+2*b-2)) = 0 := by
    have e := hr (8*b*(a+2*b-2)) (by exact_mod_cast hp.ne')
    push_cast at e
    exact e
  have ht : o 2 = 0 := by simpa using hr 2 (by norm_num)
  apply hs.squares ho two_ne_zero ht hn hu mix
  have hA : OrdGe o ((4:K)+20*b+6*a) 0 := by simpa using scalar (4+20*b+6*a)
  have hB : OrdGe o ((-16:K)+8*a+16*b) 0 := by simpa using scalar (-16+8*a+16*b)
  have hG := ho.ge_add (ho.ge_add (ho.ge_neg (mult (num 20) hs.tilt))
    (mult hB hs.speed)) (mult (num 8) hh)
  convert (((hq.add ho (left hx (num 6))).add ho (left mix hA)).sub ho
    (left h₂ (num 8))).sub ho (small hG) using 1
  ring

end QS.ClockExclusion
