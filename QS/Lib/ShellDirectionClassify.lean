module

public import QS.Lib.ShellDirectionTests
import QS.Lib.ShellDirectionLast
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Descend the sign in the isotropic parametrization over the original
field and apply the invariant-space argument outside the three cones. -/

@[expose] public section

namespace QS.IndependentClock.Shell.Direction

noncomputable section

open Pole.Formula Slice MvPolynomial

variable {F : Type*} [Field F] [CharZero F] {y : ℕ → F}

omit [CharZero F] in
private theorem Proportional.cone (h : Proportional y) (j : F)
    (hj : j^2+1 = 0) (ht : y 12+j*y 5 = 0)
    (hb : y 41-j*(y 40+2*y 5) = 0) (hs : y 42+j*(2*y 40^2+4*y 5^2) = 0) :
    IsotropicCone y := by
  refine ⟨j,hj,ht,hb,h.rel,?_⟩
  linear_combination 2*hs-j*h.rel

private theorem Proportional.classify (h : Proportional y)
    (hn : ∃ i ∈ weights, y i = 1) :
    (∀ i ∈ weights, IsAlgebraic ℚ (y i)) ∨ IsotropicCone y := by
  by_cases hu : y 5 = 0
  · have hv : y 12 = 0 := by simpa [hu] using h.nv
    by_cases ha : y 40 = 0
    · have hb : y 41 = 0 := by simpa [hu,ha] using h.nb
      have hx : y 4 = 1 := by simpa [weights,hu,hv,ha,hb] using hn
      left
      intro i hi
      simp only [weights,List.mem_cons,List.not_mem_nil,or_false] at hi
      rw [← mem_algebraicClosure_iff]
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> simp [hx,hu,hv,ha,hb]
    right
    apply h.cone (y 41/y 40)
    · field_simp
      simpa [hu] using h.nb
    · simp [hu,hv]
    · simp [hu,ha]
    rw [hu]
    field_simp
    have hs := h.bs
    rw [hu] at hs
    linear_combination hs
  right
  apply h.cone (-y 12/y 5)
  · field_simp
    simpa using h.nv
  · field_simp
    ring
  · field_simp
    linear_combination h.vb
  field_simp
  linear_combination h.vs

omit [CharZero F] in
private theorem scale_point (hn : ∃ i ∈ weights, y i = 1) : Direction.Scale (point y) := by
  obtain ⟨i,hi,hz⟩ := hn
  simp only [weights,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl,hz⟩
  · exact ⟨1,rfl,hz⟩
  · exact ⟨2,rfl,hz⟩
  · exact ⟨3,rfl,hz⟩
  exact ⟨4,rfl,hz⟩

/-- Homogeneity for passing from an unscaled flow to a projective point.
Values outside the six slots are immaterial. -/
theorem scale_value {R : Type*} [CommRing R] {u v : ℕ → R} (r : R)
    (h : ∀ i ∈ coords, v i = r ^ Lie.wt i * u i)
    (f : Term) {n} (hf : Lie.homogeneous f n) :
    value v f = r^n * value u f := by
  induction f generalizing n with
  | c z => rcases hf with rfl|rfl <;> simp [value]
  | v i =>
    obtain ⟨hi,rfl⟩ := hf
    exact h i hi
  | plus f g a b => rw [value,value,a hf.1,b hf.2,mul_add]
  | times f g a b =>
    obtain ⟨_,_,rfl,ha,hb⟩ := hf
    rw [value,value,a ha,b hb,pow_add]
    ring
  | sq f a =>
    obtain ⟨_,rfl,ha⟩ := hf
    rw [value,value,a ha,pow_add,mul_pow,pow_two]

theorem scale_jet {R : Type*} [CommRing R] {u v : ℕ → R} (r : R)
    (h : ∀ i ∈ coords, v i = r ^ Lie.wt i * u i) (n : ℕ) :
    value v (Lie.jet n) = r^(4+n) * value u (Lie.jet n) :=
  scale_value r h _ (shape_jet n)

theorem point_jets (hj : ∀ n : ℕ, n < 10 → value y (Lie.jet n) = 0) :
    ∀ i, aeval (point y) (J i) = 0 := by
  intro i
  rw [eval_J]
  have he (k) (hk : k ∈ coords) :
      slots (y 4) (y 5) (y 12) (y 40) (y 41) (y 42) k = (1:F) ^ Lie.wt k * y k := by
    rw [one_pow,one_mul]
    simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hs := scale_jet 1 he i.val
  rw [hj i.val i.isLt,mul_zero] at hs
  exact hs

/-- Classification over any characteristic-zero field, conditional only
on the rational spanning identity in weight fifteen. -/
theorem classify (hc₀ : CutSpans) (hn : ∃ i ∈ weights, y i = 1)
    (hj : ∀ n : ℕ, n < 10 → value y (Lie.jet n) = 0) :
    (∀ i ∈ coords, IsAlgebraic ℚ (y i)) ∨
      VerticalCone y ∨ AngularCone y ∨ IsotropicCone y := by
  have hq : value y quartic = 0 := hj 0 (by decide)
  by_cases hv : Pass (point y) onV
  · exact Or.inr (Or.inl hv.vertical)
  by_cases ha : Pass (point y) onA
  · exact Or.inr (Or.inr (Or.inl ha.angular))
  by_cases hi : Pass (point y) onI
  · rcases hi.proportional.classify hn with h|h
    · exact Or.inl (all_coords hq h)
    exact Or.inr (Or.inr (Or.inr h))
  have hs := scale_point hn
  have h := algebraic hc₀ hs (point_jets hj) (separate hs hv ha hi)
  left
  apply all_coords hq
  intro i hmem
  simp only [weights,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl|rfl|rfl|rfl|rfl
  · exact h 0 rfl
  · exact h 1 rfl
  · exact h 2 rfl
  · exact h 3 rfl
  exact h 4 rfl

end
end QS.IndependentClock.Shell.Direction
