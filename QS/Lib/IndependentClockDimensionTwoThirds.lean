module

public import QS.Lib.IndependentClockDimensionLimits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exceptional limit a = 2/3. The quartic to first order and
the two logarithmic rates leave no nonconstant branch. The original
slope is real, so the exact stationary point is also excluded. -/

@[expose] public section

namespace QS.IndependentClock.Direction

open AtPole

def slopeFactor {K : Type*} [CommRing K] (a : K) := 156*a^3+65*a^2-730*a+1048

def obstruction {K : Type*} [CommRing K] (a v m u r d : K) :=
  3*a*slopeFactor a*(d-2*v)-56*coeff a v*(r+3*a)+
    (117*tail a v m u-290)*(r+3*a)*(d-2*v)

variable {K : Type*} [Field K] [CharZero K] {D : Derivation ℤ K K}
  {t a b l : K} {o : K → ℚ}

namespace Principal

variable (q : Principal D t a b l)
include q

omit [CharZero K] in
theorem projected (hv : t*b ≠ 0) :
    obstruction a (t*b) (mult D t a b) (logD D t) (logD D (3*a-2))
      (logD D (117*t^2+145)) = 0 := by
  have hf :
      (3*a-2)*slopeFactor a + (117*t^2+145)*coeff a (t*b) +
        (t*b)*(117*tail a (t*b) (mult D t a b) (logD D t)-290) = 0 := by
    have hh := q.shape
    unfold slopeFactor constant coeff at *
    linear_combination 117*hh
  apply mul_left_cancel₀ hv
  unfold obstruction
  linear_combination
    (logD D (3*a-2)+3*a)*(logD D (117*t^2+145)-2*(t*b))*hf -
    slopeFactor a*(logD D (117*t^2+145)-2*(t*b))*q.r_log -
    coeff a (t*b)*(logD D (3*a-2)+3*a)*q.d_log

variable (h : Horizon D o)
include h

theorem exponent (ha : Near o a (2/3)) (hv : Near o (t*b) 0) (hb : b ≠ 0) :
    expn o b = -8/3 ∨ expn o b = -4 := by
  by_cases hm : expn o b+2+2/3-0 = 0
  · exact Or.inl (by linarith)
  have hl := near_mult h ha hv
  have hn : l ≠ 0 := by rw [q.l_eq]; exact mul_ne_zero (hl.unit h hm).1 hb
  have hh := h.log l
  rw [q.l_log hn, q.l_eq, h.exp_scale hl hm b, mul_assoc (2 : K) t b] at hh
  have ht := ((((Near.num o 6).neg h).mul h ha).add h ((Near.num o 2).mul h hv)).unique h hh
  exact Or.inr (by linarith)

theorem exclude (ha : Near o a (2/3)) (hv : Near o (t*b) 0)
    (hd : Near o (117*t^2+145) 0) : False := by
  have hd' := hd.exp_neg q.real
  have hs := (h.log (117*t^2+145)).sub h ((Near.num o 2).mul h hv)
  have hs' : expn o (117*t^2+145)-2*0 ≠ 0 := by linarith
  have hn : t*b ≠ 0 := by
    intro hz
    have he := q.d_log
    rw [hz,mul_zero] at he
    apply mul_ne_zero (hs.unit h hs').1 q.real
    rw [hz, mul_zero, sub_zero]; simpa using he
  have ht := left_ne_zero_of_mul hn
  have hb := right_ne_zero_of_mul hn
  have ht' : expn o t = 0 := by
    have hu := (hd.sub h (Near.num o 145)).div h (Near.num o 117) (by norm_num)
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (by norm_num : (117:K) ≠ 0)] at hu
    have hh := hu.exp_zero h (by norm_num)
    rw [sq,h.exp_mul ht ht] at hh
    linarith
  have hm := near_mult h ha hv
  have hx := near_tail h ha hv hm (h.log t)
  have h₀ := (h.log (3*a-2)).add h ((Near.num o 3).mul h ha)
  have h₁ := (Near.num o 117).mul h hx |>.sub h (Near.num o 290)
  have h₂ := (((Near.num o 156).mul h (ha.pow h 3)).add h
    ((Near.num o 65).mul h (ha.pow h 2))).sub h ((Near.num o 730).mul h ha) |>.add h (Near.num o 1048)
  have h₃ := ((((Near.num o 3).mul h ha).mul h h₂).mul h hs).sub h
    (((Near.num o 56).mul h (near_coeff h ha hv)).mul h h₀)
  have hh := (h₃.add h ((h₁.mul h h₀).mul h hs)).eq_zero h (q.projected hn)
  rw [ht'] at hh
  have hr : expn o (3*a-2)+3*(2/3) ≠ 0 := by
    intro h'
    rw [h'] at hh
    norm_num at hh
    linarith
  have hrd := h.exp_scale h₀ hr (3*a-2)
  have hdd := h.exp_scale hs hs' (117*t^2+145)
  rw [q.r_log, h.exp_scale ((Near.num o 3).mul h ha) (by norm_num),
    h.exp_mul ht hb, ht', zero_add] at hrd
  rw [q.d_log, h.exp_scale ((Near.num o 56).neg h) (by norm_num),
    h.exp_mul ht hb, ht', zero_add] at hdd
  rw [← hrd, ← hdd] at hh
  rcases q.exponent h ha hv hb with he | he <;>
    rw [he] at hh <;> norm_num [tail,linear,coeff] at hh

theorem conic : a = 0 ∧ l = 0 ∧ (b+2*t)^2 = 2*(1+t^2) := by
  obtain ⟨hv,hh⟩ := q.alternatives h
  rcases hh with ⟨ha,hl⟩ | ⟨ha,hd⟩
  · have hn := (((Near.num o 4).add h hv).unit h (by norm_num)).1
    exact ⟨ha,hl,sub_eq_zero.mp ((mul_eq_zero.mp (q.factor ha hl)).resolve_left hn)⟩
  exact (q.exclude h ha hv hd).elim

end Principal
end QS.IndependentClock.Direction
