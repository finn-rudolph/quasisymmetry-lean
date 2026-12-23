module

public import QS.Lib.IndependentClockExclusionHarmonics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Separation and algebra **after** comparison of ordinary jet coefficients. In the steep case we
separate the scalar part first, so no exception at a = 2 is needed. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock MomentField

noncomputable section

def R (E T : ℂ) := 3648*E^3 + 2744*E^2 - (120*E+110)*T - 1902*E - 1315
def L (E T : ℂ) := T/200 - 19*E^2/125 + 89*E/1000 + 161/2000
def H (E T : ℂ) := 2*L E T + 89/600 - 3*E/50

theorem fast_residual {E T : ℂ} (hr : R E T = 0) (hl : L E T = 0) (hh : H E T = 0) :
    False := by
  have he : E = 89/36 := by
    unfold H at hh
    linear_combination (100/3)*hl - (50/3)*hh
  rw [he] at hr hl
  unfold R at hr
  unfold L at hl
  apply (show (398483/27 : ℂ) ≠ 0 by norm_num)
  linear_combination hr + 200*(120*(89/36)+110)*hl

def steepNum (a : ℚ) :=
  a^2*(1640*a^5 + 7059*a^4 + 10264*a^3 + 6932*a^2 + 2208*a + 256)
def steepDen (a : ℚ) := 20*(4*a^2-a-2)

theorem steep_scalar {a : ℚ} (ha : 1 < a) :
    ((-steepNum a / steepDen a : ℚ) : ℂ) ≠ 0 := by
  have hp : 0 < a := by linarith
  have hn : 0 < steepNum a := by unfold steepNum; positivity
  have hd : 0 < steepDen a := by unfold steepDen; nlinarith
  exact_mod_cast (div_ne_zero (neg_ne_zero.mpr hn.ne') hd.ne')

def shallow₀ (v : ℚ) := 2*(v+1)^2*(4*v+1)/15
def shallow₁ (v : ℚ) :=
  -(v+2)*(3*v+2)*(320*v^4+1076*v^3+1367*v^2+780*v+168)/(10*(5*v+3)^2)

theorem shallow_scalar {a : ℚ} (ha : 0 < a) :
    shallow₀ (1/a) ≠ 0 ∧ shallow₁ (1/a) ≠ 0 := by
  have hp : 0 < 1/a := by positivity
  constructor
  · unfold shallow₀; positivity
  unfold shallow₁
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ?_) ?_) ?_) ?_ <;>
    positivity

namespace Site

variable (u : Site)

def N : ℂ := u.d.profiles.n

theorem N_ne : u.N ≠ 0 := u.data.n_ne

structure FastResult (A E T : ℂ) : Prop where
  tilt : 2*A^2+u.N^2 = 0
  scalar : R E T = 0
  mixed : ∃ z, Higher u.o (u.test z (u.N^2*L E T) (u.N*A*H E T)
    (-(u.N^2)/50) (-(u.N*A)/50)) 0

theorem no_fast {A E T : ℂ} (h : u.FastResult A E T) : False := by
  have ha : A ≠ 0 := by
    intro he
    have hh := h.tilt
    rw [he] at hh
    apply pow_ne_zero 2 u.N_ne
    simpa using hh
  obtain ⟨z,hz⟩ := h.mixed
  obtain ⟨_,h₁,h₂⟩ := u.separate hz
  rcases u.data.pairs with hp|hp
  · obtain ⟨hl,hh⟩ := h₁ hp
    exact fast_residual h.scalar ((mul_eq_zero.mp hl).resolve_left (pow_ne_zero _ u.N_ne))
      ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero u.N_ne ha))
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ u.N_ne)) (by norm_num) (h₂ hp).1

def root (i : Bool) : ℂ := if i then 5/583 else -1/9
def required (i : Bool) : ℂ := if i then 1949/1166 else -13/18
def last (i : Bool) : ℂ := if i then 242186048/87875 else 1056/25

structure LinearResult (i : Bool) (E : ℂ) : Prop where
  moving : ∃ z, Higher u.o (u.test z 0 (4*(E-required i)) 0 4) 0
  constant : E = required i → ¬u.present 2 2 → last i = 0

theorem no_linear {i E} (h : u.LinearResult i E) (h₁ : u.present 1 1) : False := by
  obtain ⟨z,hz⟩ := h.moving
  obtain ⟨_,ha,hb⟩ := u.separate hz
  have he := sub_eq_zero.mp ((mul_eq_zero.mp (ha h₁).2).resolve_left (by norm_num))
  have h₂ : ¬ u.present 2 2 := fun hh => (show (4:ℂ) ≠ 0 by norm_num) (hb hh).2
  have hn := h.constant he h₂
  cases i <;> norm_num [last] at hn

theorem no_mixed {z S : ℂ} (hS : S ≠ 0)
    (h : Higher u.o (u.test z (9*S/(2*u.N)) 0 0 0) 0) (ha : u.present 1 1) : False :=
  div_ne_zero (mul_ne_zero (by norm_num) hS) (mul_ne_zero two_ne_zero u.N_ne)
    ((u.separate h).2.1 ha).1

theorem no_second {z : ℂ} (h : Higher u.o (u.test z 0 0 0 4) 0)
    (ha : u.present 2 2) : False :=
  (show (4:ℂ) ≠ 0 by norm_num) ((u.separate h).2.2 ha).2

end Site
end
end QS.ClockExclusion
