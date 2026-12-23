module

public import QS.Lib.IndependentClockExclusionLogColumn
import Mathlib.Tactic.LinearCombination

/-! Rate two in both dimensions. At g = −1 put z = T ΔT and w = T n B at Z¹ (zero at Z⁰). Divide
the C row by T. The Riccati equation makes the tilt coefficient x constant in the log
variable. The kernel at the highest log degree requires ΔU = 2z/3, so the derivative column is
just the rate derivative of that combination of the two columns. -/

@[expose] public section

namespace QS.ClockExclusion.Corner

noncomputable section

variable {K : Type*} [Field K] {x y l w : K}

/-- Tilt, transverse rate, derivative along the kernel, source. -/
structure Block (x y l w : K) : Prop where
  q : -20*x/9+2*y-8*l/3 = 0
  c : -13*x/2+33*y/4-37*l/4 = 0
  m : 148*x-180*y+219*l+2*w = 0
  n : 3152*x/135-356*y/15+1298*l/45-4*w/15 = 0

/-- Here a_i, z_i are derivatives of the two log polynomials
evaluated at zero. We only require the top two levels of each
differentiated system. -/
structure Coupled (x w : K) (a z : ℕ → K) : Prop where
  finite : ∃ d, ∀ i ≥ d, a i = 0 ∧ z i = 0
  compare : ∀ i, (∀ j > i+1, a j = 0 ∧ z j = 0) → a (i+1) = 2*z (i+1)/3 →
    Block (if i = 0 then x else 0) (a i-2*z i/3) (z (i+1)) (if i = 0 then w else 0)

def AtTwo (x w : K) := ∃ a z, Coupled x w a z

variable [CharZero K]

theorem Block.vanish (h : Block x y l w) : x = 0 ∧ y = 0 ∧ l = 0 ∧ w = 0 := by
  have hc : 8*x/3+7*l/4 = 0 := by linear_combination h.c-33*h.q/8
  have hm : -52*x-21*l+2*w = 0 := by linear_combination h.m+90*h.q
  have hn : -136*x/45-126*l/45-4*w/15 = 0 := by linear_combination h.n+178*h.q/15
  have hl : l = 0 := by linear_combination (15/14)*(hn+2*hm/15+56*hc/15)
  have hx : x = 0 := by rw [hl] at hc; linear_combination 3*hc/8
  rw [hl,hx] at hm
  have hq := h.q
  rw [hl,hx] at hq
  exact ⟨hx,by linear_combination hq/2,hl,by linear_combination hm/2⟩

theorem AtTwo.vanish (h : AtTwo x w) : x = 0 ∧ w = 0 := by
  obtain ⟨a,z,h⟩ := h
  suffices ∀ d, (∀ j > d, a j = 0 ∧ z j = 0) → a d = 2*z d/3 → x = 0 ∧ w = 0 by
    obtain ⟨d,hd⟩ := h.finite
    obtain ⟨ha,hz⟩ := hd d le_rfl
    exact this d (fun j hj => hd j hj.le) (by rw [ha,hz,mul_zero,zero_div])
  intro d
  induction d with
  | zero =>
    intro ht _
    have hh := (h.compare 0 (fun j hj => ht j (by omega))
      (by rw [(ht 1 (by decide)).1,(ht 1 (by decide)).2,mul_zero,zero_div])).vanish
    exact ⟨hh.1,hh.2.2.2⟩
  | succ i ih =>
    intro ht he
    have hh := (h.compare i ht he).vanish
    apply ih _ (sub_eq_zero.mp hh.2.1)
    intro j hj
    rcases (show i+1 ≤ j from hj).eq_or_lt with rfl|hl
    · exact ⟨by rw [he,hh.2.2.1,mul_zero,zero_div],hh.2.2.1⟩
    exact ht j hl

end
end QS.ClockExclusion.Corner
