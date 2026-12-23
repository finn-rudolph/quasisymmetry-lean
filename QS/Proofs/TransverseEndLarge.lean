module

public import QS.Data.TransverseEndBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At either end a tilt larger than 1 and 1/K forces speed at the tilt scale and kills the top spin coefficient. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

variable {z : Jet F} {s : Scale o z.K E} {J : F}
variable {k c : ℚ} {Y X P T : E}

def MatchRange (k a : ℚ) : Prop := (k = 2 ∧ -(1/2:ℚ) < a) ∨ (k = -2 ∧ 2 < a)

theorem EndJet.spinTop (d : EndJet z s J b Y) (hk : s.Top z.K k 1)
    (hx : s.Top z.X a X) (w : a ≤ b) (e : -k < a+b+k) :
    s.Top z.T (a+b+k) (X*((a:E)*Y-if a=b then X else 0)/2) := by
  have p := d.diff d.X hx
  have r := hk.recip d.flow.unit
  have f : s.Top (z.X^2) (a+b) (X*(if a=b then X else 0)) := by
    rcases w.eq_or_lt with t|t
    · rw [if_pos t,← sq]
      exact (hx.pow 2).change (by push_cast; linarith)
    rw [if_neg t.ne,mul_zero]
    exact (hx.pow 2).raise (by push_cast; linarith)
  have u := (((hk.mul (p.sub f)).change (show k+(a+b) = a+b+k by ring)).addLow r e).divNum 2
  rw [d.flow.toRates.spin_eq]
  exact u.trans (by ring)

theorem EndJet.speedInf (d : EndJet z s J b Y) (hk : s.Top z.K 2 1) :
    s.Top (z.p-z.X) b Y :=
  (d.speed hk).trans (by norm_num <;> ring)

theorem EndJet.speedZero (d : EndJet z s J b Y) (hk : s.Top z.K (-2) 1) :
    s.Top (z.p-z.X) b (-Y) :=
  (d.speed hk).trans (by push_cast; ring)

theorem EndJet.vel (d : EndJet z s J b Y) (hk : s.Top z.K k 1)
    (hx : s.Top z.X b X) :
    s.Top z.p b (X+(k:E)*Y/2) := by
  simpa only [show z.X+(z.p-z.X) = z.p by ring] using hx.add (d.speed hk)

private theorem matchedInf (a : ℚ) (g : -(1/2:ℚ) < a) (h : Correct z)
    (d : PairTop z s z.X z.p z.T 2 a a a (2*a+2) X Y (X+Y) T)
    (e : T = X*((a:E)*Y-X)/2) : T = 0 := by
  by_contra n
  have q := (mul_eq_zero.mp (edge_InfMatchQ g h.Q d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  have r := (mul_eq_zero.mp (edge_InfMatchC g h.C d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  have b : (31*(a:E)+26)*X*Y = 0 := by linear_combination 4*q - r - 10*e
  have m : 31*(a:E)+26 ≠ 0 := by exact_mod_cast (show 31*a+26 ≠ 0 by linarith)
  have nx : X ≠ 0 := by intro x; rw [x,zero_mul,zero_div] at e; exact n e
  have y := (mul_eq_zero.mp b).resolve_left (mul_ne_zero m nx)
  rw [y] at e q
  exact n (by linear_combination -q - 2*e)

private theorem matchedZero (a : ℚ) (g : 2 < a) (h : Correct z)
    (d : PairTop z s z.X z.p z.T (-2) a a a (2*a-2) X Y (X + -Y) T)
    (e : T = X*((a:E)*Y-X)/2) : T = 0 := by
  by_contra n
  have q := (mul_eq_zero.mp (edge_ZerMatchQ g h.Q d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  have r := (mul_eq_zero.mp (edge_ZerMatchC g h.C d)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  have b : (31*(a:E)-26)*X*Y = 0 := by linear_combination 4*q - r - 10*e
  have m : 31*(a:E)-26 ≠ 0 := by exact_mod_cast (show 31*a-26 ≠ 0 by linarith)
  have nx : X ≠ 0 := by intro x; rw [x,zero_mul,zero_div] at e; exact n e
  have y := (mul_eq_zero.mp b).resolve_left (mul_ne_zero m nx)
  rw [y] at e q
  exact n (by linear_combination -q - 2*e)

theorem EndJet.matched (d : EndJet z s J a Y) (h : Correct z) (hk : s.Top z.K k 1)
    (range : MatchRange k a) (hx : s.Top z.X a X) :
    s.Top z.T (2*a+k) 0 ∧ (X = 0 ∨ X = (a:E)*Y) := by
  have t := d.spinTop hk hx le_rfl (by rcases range with ⟨rfl,l⟩|⟨rfl,l⟩ <;> linarith)
  rw [if_pos rfl,← two_mul] at t
  have zt : X*((a:E)*Y-X)/2 = 0 := by
    rcases range with ⟨rfl,g⟩|⟨rfl,g⟩
    · have p := hx.add (d.speedInf hk)
      rw [show z.X+(z.p-z.X) = z.p by ring] at p
      exact matchedInf a g h (d.pair hk hx p t) rfl
    have p := hx.add (d.speedZero hk)
    rw [show z.X+(z.p-z.X) = z.p by ring] at p
    rw [← sub_eq_add_neg] at t
    exact matchedZero a g h (d.pair hk hx p t) rfl
  refine ⟨t.trans zt,?_⟩
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp zt).resolve_right two_ne_zero)).imp_right
    fun e => (sub_eq_zero.mp e).symm


theorem EndJet.large (d : EndJet z s J b Y) (h : Correct z) (hk : s.Top z.K k 1)
    (n : Y ≠ 0) (range : MatchRange k a) (pa : 0 < a)
    (hx : s.Top z.X a X) (nx : X ≠ 0) :
    b = a ∧ X = (a:E)*Y ∧ s.Top z.T (2*a+k) 0 := by
  rcases lt_trichotomy b a with l|l|l
  · obtain ⟨_,eq⟩ := (d.weaken l).matched h hk range hx
    exact (nx ((eq.resolve_left nx).trans (mul_zero _))).elim
  · subst b
    obtain ⟨t,eq⟩ := d.matched h hk range hx
    exact ⟨rfl,eq.resolve_left nx,t⟩
  have t := d.spinTop hk hx l.le (by rcases range with ⟨rfl,g⟩|⟨rfl,g⟩ <;> linarith)
  rw [if_neg l.ne,sub_zero] at t
  have na : (a:E) ≠ 0 := Rat.cast_ne_zero.mpr pa.ne'
  have nn := mul_ne_zero (mul_ne_zero (show (8:E) ≠ 0 by norm_num)
    (pow_ne_zero 2 (div_ne_zero (mul_ne_zero nx (mul_ne_zero na n)) two_ne_zero))) (pow_ne_zero 2 n)
  exfalso
  rcases range with ⟨rfl,g⟩|⟨rfl,g⟩
  · have p := (d.speedInf hk).addLow hx l
    rw [sub_add_cancel] at p
    have f := edge_InfFasterQ g l h.Q (d.pair hk hx p t)
    exact (mul_ne_zero (mul_ne_zero nn (by exact_mod_cast (show a+b+2 ≠ 0 by linarith)))
      (by exact_mod_cast (show 2*a+3*b+2 ≠ 0 by linarith))) f
  · have p := (d.speedZero hk).addLow hx l
    rw [sub_add_cancel] at p
    rw [← sub_eq_add_neg] at t
    have f := edge_ZerFasterQ g l h.Q (d.pair hk hx p t)
    exact (mul_ne_zero (mul_ne_zero nn (by exact_mod_cast (show a+b-2 ≠ 0 by linarith)))
      (by exact_mod_cast (show 2*a+3*b-2 ≠ 0 by linarith))) f

end

end QS.RankTransverse.V
