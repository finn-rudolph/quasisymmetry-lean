module

public import QS.Lib.IndependentClockDimensionFamilies
public import QS.Lib.IndependentClockDimensionLift
import Mathlib.Tactic.Ring

/-! The four functions A,B,S,G have independent differentials in the
normal variables at u=1 on either branch. In particular G includes
the deviation of the second polar coordinate. The other two small
variables are the scaled reciprocal norm and the reciprocal tilt. -/

@[expose] public section

namespace QS.IndependentClock.Horizon

open ActiveClock ActiveClock.Polar Slice MomentField

variable {K : Type*} [Field K]

def u (x : ℕ → K) := ratio x 4 5
def v (x : ℕ → K) := ratio x 4 12
def a (x : ℕ → K) := ratio x 4 40
def A (x : ℕ → K) := (1+4*u x)*a x+u x
def B (x : ℕ → K) := u x*ratio x 4 41+v x*(a x+2*u x)
def S (x : ℕ → K) := u x*(2*second x 4)+v x*(u x+a x+4*u x*a x-4*a x^2-8*u x^2)
def G (x : ℕ → K) := u x^2+v x^2
def y (x : ℕ → K) := x 0^2/Slice.norm x
def c (x : ℕ → K) := (x 4)⁻¹
def normals (x : ℕ → K) := [A x,B x,S x,G x,y x,c x]

variable {x : ℕ → K} {D : Derivation ℤ K K}
  {V : ValuationSubring K} {r : K} {o : K → ℚ}

structure Direction (V : ValuationSubring K) (x : ℕ → K) (r : K) : Prop where
  scale : Lift.Largest V (normals x) r
  small : r ∈ V.nonunits
  thin : c x/r ∈ V.nonunits

theorem conic (h : Orbit x D) : c x ^ 2 = (x 0)⁻¹^2*y x*G x := by
  have hk : x 0 ≠ 0 := left_ne_zero_of_mul (h.model.guard_k.symm ▸ one_ne_zero)
  have hg : Slice.norm x ≠ 0 := right_ne_zero_of_mul (h.guard.symm ▸ one_ne_zero)
  have hh : G x = c x^2*Slice.norm x := by unfold G c u v ratio Slice.norm; ring
  rw [hh,y,← mul_div_assoc,← mul_pow,inv_mul_cancel₀ hk,one_pow,one_div,
    mul_comm _ (Slice.norm x),inv_mul_cancel_left₀ hg]

variable [Algebra ℝ K] {F : IntermediateField ℝ K}

theorem select (w : Shell.Site F o D x 4) (i : Isotropic F o x)
    (hv : ∀ z, Higher o z 0 → z ∈ V.nonunits) (hk : (x 0)⁻¹ ∈ V.nonunits) :
    ∃ r, Direction V x r := by
  have hn : c x ≠ 0 := inv_ne_zero i.scale.nz
  obtain ⟨r,hr⟩ := Lift.choose V (normals x) (by simp [normals]) hn
  have h₁ : x 0 ≠ 0 := left_ne_zero_of_mul (w.orbit.model.guard_k.symm ▸ one_ne_zero)
  have h₂ : o (x 0) = 0 := w.pole.unit _ (w.ground 0 (by decide)
    (by decide) (by decide) (by decide) (by decide)) h₁
  have hy : Higher o (y x) 0 := by
    have hh := w.pole.order.ge_div (w.pole.order.ge_pow (OrdGe.of_eq h₂) 2) w.norm_ne
    rw [w.pole.pole] at hh
    exact Higher.of_ge hh (by norm_num)
  refine ⟨r,hr,hv _ ?_,Lift.conic (hr.bounded _ (by simp [normals]))
    (hr.bounded _ (by simp [normals])) hk (conic w.orbit)⟩
  have hm := hr.mem
  simp only [normals,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact i.a
  · exact i.b
  · exact i.s
  · exact i.g
  · exact hy
  exact w.small

omit [Algebra ℝ K] in
theorem Direction.nonzero (h : Direction V x r) (hy : y x/r ∈ V.nonunits)
    (ha : A x/r ∈ V.nonunits) (hb : B x/r ∈ V.nonunits)
    (hs : S x/r ∈ V.nonunits) (hg : G x/r ∈ V.nonunits) : False := by
  apply h.scale.large
  intro z hz
  simp only [normals,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact h.thin

end QS.IndependentClock.Horizon
