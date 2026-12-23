module

public import QS.Lib.ParticularAlgSlopes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Slopes

open Cert Symbols Symbols.Form

noncomputable section

variable {R : Type} [CommRing R]

def points (Q T Y : R) : ℕ → R
  | 0 => Q
  | 1 => T
  | 2 => Y
  | _ => 0

def cubic (Q T Y : R) :=
  Q*(Q-Y)*(Q+Y)*(Y-Q-6) - T^2 + T*(2*Q^2-Q*Y+5*Q-(Y^2+Y+6))

structure System (D : Derivation ℤ R R) (Q T Y : R) : Prop where
  first : D Q = T + 2*Q*(Y+1)
  second : D T = 2*(Q*(Y^2-Q^2)+2*T*(Q+Y+1))
  third : D Y = 2*Y*(Y+1)
  row : cubic Q T Y = 0

variable {Q T Y : R} {D : Derivation ℤ R R}

theorem System.step (h : System D Q T Y) {p r : CPoly} (hc : checkDeriv 0 0 comps p r = true)
    (he : eval (points Q T Y) p = 0) : eval (points Q T Y) r = 0 := by
  have hf : ∀ c ∈ comps,
      eval (points Q T Y) c.2 = mono (points Q T Y) (dropVar 0 c.1)*D (points Q T Y c.1) := by
    intro c hc
    simp only [comps, List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [Form.sound dq _ (by decide +kernel)]
      simp only [dropVar,Nat.zero_sub,ite_self,mono_zero,one_mul,dq,scale,value,points,q,t,y,h.first]
      ring
    · rw [Form.sound dt _ (by decide +kernel)]
      simp only [dropVar,Nat.zero_sub,ite_self,mono_zero,one_mul,dt,scale,value,points,q,t,y,Form.sq,h.second]
      ring
    · rw [Form.sound dy _ (by decide +kernel)]
      simp only [dropVar,Nat.zero_sub,ite_self,mono_zero,one_mul,dy,scale,value,points,y,h.third]
      ring
  have hz : ∀ j, j ∉ comps.map Prod.fst → D (points Q T Y j) = 0 := by
    intro j hj
    match j with
    | 0 | 1 | 2 => simp [comps] at hj
    | l+3 => exact map_zero D
  rw [checkDeriv_sound _ _ _ _ _ hc _ D hf hz,he,map_zero,mul_zero,mul_zero,zero_mul,sub_zero]

theorem System.initial (h : System D Q T Y) : eval (points Q T Y) r0 = 0 := by
  rw [r0,Form.sound m _ (by decide +kernel)]
  simp only [m,q,t,y,scale,Form.sq,value,points]
  have he := h.row
  unfold cubic at he
  linear_combination he

variable [Algebra ℂ R]

theorem System.boundary (h : System D Q T Y) (hy : IsUnit Y) : T = 0 := by
  have h₀ := h.initial
  have h₁ := h.step c1 h₀
  have h₂ := h.step c2 h₁
  have h₃ := h.step c3 h₂
  have h₄ := h.step c4 h₃
  have h₅ := h.step c5 h₄
  have he := checkSum_sound (points Q T Y) witness check
  simp only [witness,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    h₀,h₁,h₂,h₃,h₄,h₅,mul_zero,zero_add,add_zero] at he
  rw [Form.sound (num _) _ (by decide +kernel),Form.sound (mul t y) _ (by decide +kernel)] at he
  simp only [value,points,t,y, Int.cast_neg,Int.cast_natCast] at he
  have hf : IsUnit (-(factor:R)) := by
    have ht : IsUnit (factor:ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by decide +kernel))
    simpa only [map_natCast] using (ht.map (algebraMap ℂ R)).neg
  exact hy.mul_right_cancel ((hf.mul_left_cancel (he.trans (mul_zero _).symm)).trans
    (zero_mul _).symm)

theorem System.product (h : System D Q T Y) (hy : IsUnit Y) :
    Q*(Q-Y)*(Q+Y) = 0 := by
  have ht := h.boundary hy
  have he := h.second
  rw [ht,map_zero,mul_zero,zero_mul,add_zero] at he
  have hu : IsUnit (2:R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:ℂ) ≠ 0)).map
      (algebraMap ℂ R)
  apply hu.mul_left_cancel
  linear_combination he

end

end QS.ParticularAlg.Slopes
