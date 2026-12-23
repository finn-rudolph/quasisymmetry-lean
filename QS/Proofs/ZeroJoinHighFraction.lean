module

public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Extend a single additive derivation from a domain to its fraction
field. The characterization by an uncleared denominator works for every
representation of the same fraction. -/

public section

namespace QS.Meridian.High

open nonZeroDivisors

variable {A K : Type} [CommRing A] [Field K]

theorem extend_diff (p : A →+* K) (hi : Function.Injective p)
    (hr : ∀ x, ∃ a s, p s ≠ 0 ∧ p a = p s*x)
    (D : A →+ A) (hd : ∀ a b, D (a*b) = D a*b+a*D b) :
    ∃ T : K →+ K, (∀ a b, T (a*b) = T a*b+a*T b) ∧ ∀ a, T (p a) = p (D a) := by
  have h (x : K) : ∃ y : K, ∀ a s, p s ≠ 0 → p a = p s*x → p (D a) = p (D s)*x + p s*y := by
    obtain ⟨b,t,ht,hb⟩ := hr x
    refine ⟨(p (D b)-p (D t)*x)/p t,fun a s _ ha => ?_⟩
    have he : a*t = s*b := hi (by rw [map_mul,map_mul,ha,hb]; ring)
    have he' := congrArg p (congrArg D he)
    simp only [hd,map_add,map_mul,ha,hb] at he'
    apply mul_right_cancel₀ ht
    rw [add_mul,mul_assoc (p s),div_mul_cancel₀ _ ht]
    linear_combination he'
  choose T hT using h
  have hone : D 1 = 0 := by
    have he := hd 1 1
    simp only [mul_one,one_mul] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  have hl (a) : T (p a) = p (D a) := by
    have he := hT (p a) a 1 (by simp) (by simp)
    simpa only [hone,map_zero,zero_mul,map_one,one_mul,zero_add] using he.symm
  have ha (x y) : T (x+y) = T x + T y := by
    obtain ⟨a,s,hs,he⟩ := hr x
    obtain ⟨b,t,ht,hf⟩ := hr y
    have hst : p (s*t) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs ht
    have h₀ := hT (x+y) (a*t+s*b) (s*t) hst (by simp only [map_add,map_mul,he,hf]; ring)
    simp only [map_add,hd,map_mul,he,hf,hT x a s hs he,hT y b t ht hf] at h₀
    apply mul_left_cancel₀ (mul_ne_zero hs ht)
    linear_combination -h₀
  refine ⟨{ toFun := T, map_zero' := by simpa using hl 0, map_add' := ha },fun x y => ?_,hl⟩
  obtain ⟨a,s,hs,he⟩ := hr x
  obtain ⟨b,t,ht,hf⟩ := hr y
  have hst : p (s*t) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs ht
  have h₀ := hT (x*y) (a*b) (s*t) hst (by simp only [map_mul,he,hf]; ring)
  simp only [map_add,hd,map_mul,he,hf,hT x a s hs he,hT y b t ht hf] at h₀
  change T (x*y) = T x*y + x*T y
  apply mul_left_cancel₀ (mul_ne_zero hs ht)
  linear_combination -h₀

theorem fraction_diff [IsDomain A] [Algebra A K] [IsFractionRing A K]
    (D : A →+ A) (hd : ∀ a b, D (a*b) = D a*b+a*D b) :
    ∃ T : K →+ K, (∀ a b, T (a*b) = T a*b+a*T b) ∧
      ∀ a, T (algebraMap A K a) = algebraMap A K (D a) := by
  refine extend_diff _ (IsFractionRing.injective A K) ?_ D hd
  intro z
  obtain ⟨a,s,hs,he⟩ := IsFractionRing.div_surjective (A := A) z
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hs)
  exact ⟨a,s,hn,by rw [← he,mul_div_cancel₀ _ hn]⟩

end QS.Meridian.High
