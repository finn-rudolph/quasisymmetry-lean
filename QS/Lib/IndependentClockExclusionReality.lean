module

public import QS.Lib.IndependentClockExclusionCorner
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reality in the bounded-tilt speed -1/4 branch through order three. This is independent of the
coefficient extraction. -/

@[expose] public section

namespace QS.ClockExclusion

open Pressure ActiveClock

noncomputable section

theorem nonreal_tilt {n : ℝ} {A : ℂ} (hn : (n:ℂ) ≠ 0) (ha : 2*A^2+(n:ℂ)^2 = 0) :
    A.im ≠ 0 := by
  intro hi
  have hr := congrArg Complex.re ha
  simp [sq,Complex.mul_re,hi] at hr
  have hn' := Complex.ofReal_ne_zero.mp hn
  nlinarith [sq_pos_of_ne_zero hn']

theorem real_affine {A : ℂ} {a b : ℝ} (hn : A.im ≠ 0)
    (h : A*(a:ℂ) = (b:ℂ)) : a = 0 ∧ b = 0 := by
  have hi := congrArg Complex.im h
  simp [Complex.mul_im] at hi
  have ha := hi.resolve_left hn
  rw [ha,Complex.ofReal_zero,mul_zero] at h
  exact ⟨ha,Complex.ofReal_eq_zero.mp h.symm⟩

namespace Site

variable (u : Site)

def B₁₁ : ℂ := u.d.profiles.b 1 1
def C₂₁ : ℂ := u.d.profiles.b 2 1
def C₃₀ : ℂ := u.d.profiles.b 3 0
def C₁₂ : ℂ := u.d.profiles.b 1 2

structure FastTwo (A : ℂ) : Prop where
  tilt : 2*A^2+u.N^2 = 0
  q : u.offset = (u.d₀+4)*A^2/(6*u.N^2) + A*u.B₁₁/u.N + u.d₀/6 - 1/4

def Mthree (A : ℂ) :=
  u.C₃₀ = u.C₁₂ - 6*u.offset^2/5-13*u.offset/5-47/60-7*A*u.C₂₁/(5*u.N)

variable {u} {A : ℂ}

theorem FastTwo.profiles (h : u.FastTwo A) :
    u.B₁₁ = 0 ∧ u.d₀ = 12*u.offset+7 := by
  let p := u.d.profiles
  let e := p.b 0 2-p.b 2 0
  let d := 2-4*p.b 2 0+2*p.b 0 2-p.pp
  have hn := u.N_ne
  have hq := h.q
  have hi : A*(12*u.N*u.B₁₁) = (12*u.offset+7-u.d₀)*u.N^2 := by
    field_simp at hq
    linear_combination -(1/2)*hq-(u.d₀+4)*h.tilt
  have hl : A*((12*p.n*p.b 1 1:ℝ):ℂ) = (((12*e+7-d)*p.n^2:ℝ):ℂ) := by
    unfold e d
    push_cast
    exact hi
  obtain ⟨hb,hd⟩ := real_affine (nonreal_tilt u.N_ne h.tilt) hl
  have he : 12*u.N*u.B₁₁ = 0 := by
    change 12*(p.n:ℂ)*(p.b 1 1:ℂ) = 0
    exact_mod_cast hb
  have hd' : (12*u.offset+7-u.d₀)*u.N^2 = 0 := by rw [← hi,he,mul_zero]
  exact ⟨(mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hn),
    (sub_eq_zero.mp ((mul_eq_zero.mp hd').resolve_right (pow_ne_zero _ hn))).symm⟩

theorem FastTwo.third (h : u.FastTwo A) (hm : u.Mthree A) : u.C₂₁ = 0 := by
  let p := u.d.profiles
  let e := p.b 0 2-p.b 2 0
  have hn := u.N_ne
  have hl : A*((84*p.b 2 1:ℝ):ℂ) =
      ((60*p.n*(p.b 1 2-p.b 3 0-6*e^2/5-13*e/5-47/60):ℝ):ℂ) := by
    unfold e
    push_cast
    change A*(84*u.C₂₁) = 60*u.N*(u.C₁₂-u.C₃₀-6*u.offset^2/5-13*u.offset/5-47/60)
    rw [show u.C₃₀ = _ from hm]
    field_simp
    ring
  have hb := (real_affine (nonreal_tilt u.N_ne h.tilt) hl).1
  have he : 84*u.C₂₁ = 0 := by
    change 84*(p.b 2 1:ℂ) = 0
    exact_mod_cast hb
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

end Site
end
end QS.ClockExclusion
