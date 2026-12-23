module

public import QS.Lib.IndependentClockDimensionMotion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Three rows for the vertical correction. Their determinant at
b=0 is 14088 s, where s² = −4. Thus the determinant is a unit
at any moving b, without lifting a modular rank computation. -/

@[expose] public section

namespace QS.IndependentClock.Vertical

open Polynomial

variable {R : Type*} [CommRing R]

def f (b s : R) := -8-24*b^2-24*b*s-8*s^2
def g (b s : R) := b^4+18*b^2-16*b*s-3-13*s^2
def h (b s : R) := 32*s+56*b+8*s*b^2+8*b^3

def df (b s : R) := -48*b-24*s
def dg (b s : R) := 4*b^3+36*b-16*s
def dh (b s : R) := 56+16*s*b+24*b^2

def f₂ (b s : R) := df b s*(s+2*b)+2*f b s
def g₂ (b s : R) := dg b s*(s+2*b)+3*g b s+b*h b s
def h₂ (b s : R) := dh b s*(s+2*b)+3*h b s-b*g b s

def df₂ (b s : R) := 4*df b s-48*(s+2*b)
def dg₂ (b s : R) := 5*dg b s+(12*b^2+36)*(s+2*b)+h b s+b*dh b s
def dh₂ (b s : R) := 5*dh b s+(16*s+48*b)*(s+2*b)-g b s-b*dg b s

def f₃ (b s : R) := df₂ b s*(s+2*b)+2*f₂ b s
def g₃ (b s : R) := dg₂ b s*(s+2*b)+3*g₂ b s+b*h₂ b s
def h₃ (b s : R) := dh₂ b s*(s+2*b)+3*h₂ b s-b*g₂ b s

def det (a b c d e f g h i : R) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def minor (b s : R) := det (f b s) (g b s) (h b s)
  (f₂ b s) (g₂ b s) (h₂ b s) (f₃ b s) (g₃ b s) (h₃ b s)

theorem minor_map {S : Type*} [CommRing S] (π : R →+* S) (b s : R) :
    π (minor b s) = minor (π b) (π s) := by
  simp only [minor,det,f₃,g₃,h₃,df₂,dg₂,dh₂,f₂,g₂,h₂,df,dg,dh,f,g,h,
    map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat]

theorem minor_zero (s : R) (hs : s^2 = -4) : minor 0 s = 14088*s := by
  have hf : f 0 s = 24 := by rw [f,hs];ring
  have hg : g 0 s = 49 := by rw [g,hs];ring
  have hh : h 0 s = 32*s := by rw [h];ring
  have hf₂ : f₂ 0 s = 144 := by rw [f₂,hf,df];linear_combination -24*hs
  have hg₂ : g₂ 0 s = 211 := by rw [g₂,hg,dg];linear_combination -16*hs
  have hh₂ : h₂ 0 s = 152*s := by rw [h₂,hh,dh];ring
  have hf₃ : f₃ 0 s = 864 := by rw [f₃,hf₂,df₂,df];linear_combination -144*hs
  have hg₃ : g₃ 0 s = 681 := by rw [g₃,hg₂,dg₂,dg,hh];linear_combination -12*hs
  have hh₃ : h₃ 0 s = 623*s := by rw [h₃,hh₂,dh₂,dh,hg];linear_combination 16*s*hs
  rw [minor,hf,hg,hh,hf₂,hg₂,hh₂,hf₃,hg₃,hh₃,det]
  ring

theorem minor_ne {B F : Type*} [Field B] [Field F] [CharZero F] [Algebra B F]
    {b s : F} (ht : Transcendental B b) (hs : s^2 = -4) : minor b s ≠ 0 := by
  have ha : IsAlgebraic B s := by
    refine ⟨X^2+4,?_,?_⟩
    · intro hz
      have hh := congrArg (eval 0) hz
      have hc : (4:B) ≠ 0 := fun h₀ => by
        have hv := congrArg (algebraMap B F) h₀
        rw [map_ofNat,map_zero] at hv
        exact (by norm_num : (4:F) ≠ 0) hv
      exact hc (by simpa using hh)
    rw [map_add,map_pow,aeval_X,map_ofNat,hs,neg_add_cancel]
  let E := algebraicClosure B F
  let u : E := ⟨s,mem_algebraicClosure_iff.mpr ha⟩
  have ht' : Transcendental E b :=
    fun h => ht (isIntegral_trans b h.isIntegral).isAlgebraic
  have hn : minor (0:F) s ≠ 0 := by
    have hv : s ≠ 0 := by intro he;rw [he] at hs;norm_num at hs
    rw [minor_zero _ hs];exact mul_ne_zero (by norm_num) hv
  intro hz
  apply ht'
  refine ⟨minor X (C u),?_,?_⟩
  · intro he
    apply hn
    have hh := congrArg ((aeval (0:F) : E[X] →ₐ[E] F).toRingHom) he
    rw [minor_map,map_zero] at hh
    simpa using hh
  change (aeval b : E[X] →ₐ[E] F).toRingHom _ = 0
  rw [minor_map]
  simpa using hz

theorem invert {a b c d e f g h i x u v : R}
    (hu : IsUnit (det a b c d e f g h i))
    (h₁ : a*x+b*u+c*v = 0) (h₂ : d*x+e*u+f*v = 0) (h₃ : g*x+h*u+i*v = 0) :
    x = 0 ∧ u = 0 ∧ v = 0 := by
  refine ⟨hu.mul_right_eq_zero.mp ?_,hu.mul_right_eq_zero.mp ?_,hu.mul_right_eq_zero.mp ?_⟩
  · unfold det;linear_combination (e*i-f*h)*h₁+(c*h-b*i)*h₂+(b*f-c*e)*h₃
  · unfold det;linear_combination (f*g-d*i)*h₁+(a*i-c*g)*h₂+(c*d-a*f)*h₃
  unfold det;linear_combination (d*h-e*g)*h₁+(b*g-a*h)*h₂+(a*e-b*d)*h₃

end QS.IndependentClock.Vertical
