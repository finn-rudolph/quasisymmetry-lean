module

public import QS.Lib.ShellDirectionCut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The sixth coordinate has weight two. Once all five ordinary
coordinates are algebraic, the quartic itself suffices. -/

@[expose] public section

namespace QS.IndependentClock.Shell.Direction

noncomputable section

open Pole.Formula Slice

variable {F : Type*} [Field F] [CharZero F] {y : ℕ → F}

private def coeffS (y : ℕ → F) :=
  -24*y 4*y 12-8*y 4*y 41-128*y 5*y 12-8*y 5*y 41+56*y 12*y 40

omit [CharZero F] in
private theorem square (h : value y quartic = 0) :
    (16*y 42 + coeffS y)^2 = (coeffS y)^2 -
      32 * value (slots (y 4) (y 5) (y 12) (y 40) (y 41) 0) quartic := by
  norm_num [coeffS,quartic,cubic,quadratic,mixed,base,add,mul,value,x,p,a,b,s,t,slots] at h ⊢
  linear_combination 32*h

private theorem sixth (h : value y quartic = 0) (ha : ∀ i ∈ weights, IsAlgebraic ℚ (y i)) :
    IsAlgebraic ℚ (y 42) := by
  let E := algebraicClosure ℚ F
  have he (i) (hi : i ∈ weights) : y i ∈ E := mem_algebraicClosure_iff.mpr (ha i hi)
  have h₀ := he 4 (by decide)
  have h₁ := he 5 (by decide)
  have h₂ := he 12 (by decide)
  have h₃ := he 40 (by decide)
  have h₄ := he 41 (by decide)
  let z : ℕ → E := slots ⟨_,h₀⟩ ⟨_,h₁⟩ ⟨_,h₂⟩ ⟨_,h₃⟩ ⟨_,h₄⟩ 0
  have hz : E.val.toRingHom ∘ z = slots (y 4) (y 5) (y 12) (y 40) (y 41) 0 := by
    funext i
    simp only [Function.comp_apply,z,slots]
    split <;> rfl
  have hq : value (slots (y 4) (y 5) (y 12) (y 40) (y 41) 0) quartic ∈ E := by
    rw [← hz,← Lie.map]
    exact (value z quartic).property
  have hc : coeffS y ∈ E := by
    unfold coeffS
    repeat' first | assumption | apply E.add_mem | apply E.sub_mem | apply E.mul_mem |
      apply E.neg_mem | apply ofNat_mem
  have ht : (16*y 42+coeffS y)^2 ∈ E := by
    rw [square h]
    exact sub_mem (pow_mem hc 2) (mul_mem (ofNat_mem _ 32) hq)
  have hh : 16*y 42+coeffS y ∈ E :=
    mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by decide : 0 < 2)
      (mem_algebraicClosure_iff.mp ht))
  apply mem_algebraicClosure_iff.mp
  have hn : (16 : F) ≠ 0 := by norm_num
  rw [← inv_mul_cancel_left₀ hn (y 42)]
  exact mul_mem (inv_mem (ofNat_mem _ 16)) (by simpa using sub_mem hh hc)

theorem all_coords (h : value y quartic = 0) (ha : ∀ i ∈ weights, IsAlgebraic ℚ (y i)) :
    ∀ i ∈ coords, IsAlgebraic ℚ (y i) := by
  intro i hi
  have hc : ∀ i ∈ coords, i ∈ weights ∨ i = 42 := by decide +kernel
  rcases hc i hi with hw|rfl
  · exact ha i hw
  exact sixth h ha

end
end QS.IndependentClock.Shell.Direction
