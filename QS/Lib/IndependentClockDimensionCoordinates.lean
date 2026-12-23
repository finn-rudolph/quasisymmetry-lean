module

public import QS.Lib.IndependentClockDimensionLayers
import Mathlib.Tactic.Ring

/-! Extend scaled coordinates over a subring in triangular order. The
first seven moving slots suffice by the support tests on L, B and DL. -/

@[expose] public section

namespace QS.IndependentClock.Pole

open ActiveClock ActiveClock.Polar ActiveClock.Packed

variable {K : Type*} [Field K] {D : Derivation ℤ K K} {R : Subring K}
  {x : ℕ → K} {e : R} {y : ℕ → R} {is : List ℕ}

def Available (e : R) (x : ℕ → K) (i : ℕ) :=
  ∃ z : R, e.val ^ up i*x i = e.val ^ down i*z.val

theorem choose_point (h : ∀ i ∈ is, Available e x i) : ∃ y, Weighted e x y is := by
  classical
  have h₁ : ∀ i, ∃ z : R, i ∈ is → e.val ^ up i*x i = e.val ^ down i*z.val := by
    intro i
    by_cases hi : i ∈ is
    · obtain ⟨z,hz⟩ := h i hi
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hh => (hi hh).elim⟩
  choose y hy using h₁
  exact ⟨y,hy⟩

structure Start (e : R) (x : ℕ → K) : Prop where
  inv : e.val*x 5 = 1
  fixed : ∀ i ∈ fixedState, i ≠ 5 → i ≠ 12 → i ≠ 43 → x i ∈ R
  t : e.val*x 12 ∈ R
  a : e.val*x 40 ∈ R
  b : e.val*x 41 ∈ R
  s : e.val^2*x 42 ∈ R
  g : x 5^2*x 43 ∈ R

namespace Start

variable (h : Start e x)
include h

theorem nz : e.val ≠ 0 := left_ne_zero_of_mul (h.inv.symm ▸ one_ne_zero)

theorem avail (i : ℕ) (hi : i ∈ ratesState) : Available e x i := by
  simp only [ratesState,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (rfl | rfl | rfl) | hi
  · exact ⟨⟨_,h.a⟩,by simp [up,down,grade]⟩
  · exact ⟨⟨_,h.b⟩,by simp [up,down,grade]⟩
  · exact ⟨⟨_,h.s⟩,by simp [up,down,grade]⟩
  by_cases hp : i = 5
  · subst i
    exact ⟨1,by simp [up,down,grade,h.inv]⟩
  by_cases ht : i = 12
  · subst i
    exact ⟨⟨_,h.t⟩,by simp [up,down,grade]⟩
  by_cases hg : i = 43
  · subst i
    refine ⟨⟨_,h.g⟩,?_⟩
    rw [show up 43 = 0 by decide,pow_zero,one_mul]
    change x 43 = e.val^2*(x 5^2*x 43)
    rw [← mul_assoc,← mul_pow,h.inv,one_pow,one_mul]
  have h₀ : ∀ j ∈ fixedState, j ≠ 5 → j ≠ 12 → j ≠ 43 → up j = 0 ∧ down j = 0 :=
    by decide +kernel
  obtain ⟨hu,hd⟩ := h₀ i hi hp ht hg
  exact ⟨⟨_,h.fixed i hi hp ht hg⟩,by rw [hu,hd]⟩

theorem pivot (r : Orbit x D) (i : ℕ) (hi : i ∈ pivotState) : Available e x i := by
  obtain ⟨y,hy⟩ := choose_point h.avail
  simp only [pivotState,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (rfl | rfl) | hi
  · obtain ⟨u,hu⟩ := two_layers (n := 1) h.nz hy flow_support.1 pivot_total.1
    rw [r.L_val L_ok] at hu
    refine ⟨?_,?_⟩
    case refine_2 => rw [show down 44 = 0 by decide,pow_zero,one_mul]; exact hu
  · obtain ⟨u,hu⟩ := two_layers (n := 2) h.nz hy flow_support.2.1 pivot_total.2
    rw [r.B_val B_ok] at hu
    refine ⟨?_,?_⟩
    case refine_2 => rw [show down 45 = 0 by decide,pow_zero,one_mul]; exact hu
  exact h.avail i hi

theorem point (r : Orbit x D) : ∃ y, Weighted e x y quadState := by
  apply choose_point
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · obtain ⟨y,hy⟩ := choose_point (h.pivot r)
    obtain ⟨u,hu⟩ := two_layers (n := 2) h.nz hy flow_support.2.2.2.2 derivative_total
    rw [r.DL_val] at hu
    refine ⟨?_,?_⟩
    case refine_2 => rw [show down 46 = 0 by decide,pow_zero,one_mul]; exact hu
  exact h.pivot r i hi

end Start

namespace Weighted

variable (h : Weighted e x y quadState)
include h

theorem pivot : Weighted e x y pivotState := fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem rates : Weighted e x y ratesState :=
  fun i hi => h.pivot i (List.mem_append.mpr (Or.inr hi))

theorem coord (i : ℕ) (hi : i ∈ quadState) (hg : i ≠ 43) :
    (y i).val = e.val ^ up i*x i := by simpa [down,hg] using (h i hi).symm

theorem plain (i : ℕ) (hi : i ∈ quadState) (hg : i ≠ 43) (hu : up i = 0) :
    (y i).val = x i := by rw [h.coord i hi hg,hu,pow_zero,one_mul]

theorem one (hp : e.val*x 5 = 1) : y 5 = 1 := by
  apply Subtype.ext
  rw [h.coord 5 (by decide) (by decide),show up 5 = 1 by decide,pow_one,hp]
  rfl

theorem guard (r : Orbit x D) (hp : e.val*x 5 = 1) :
    24*((1+y 12^2)*y 43) = 1 := by
  have hh := h 43 (by decide)
  rw [show up 43 = 0 by decide,show down 43 = 2 by decide,pow_zero,one_mul] at hh
  have hg := r.guard
  rw [hh] at hg
  apply Subtype.ext
  simp only [Subring.coe_mul,show (24:R).val = (24:K) from map_ofNat R.subtype 24,Subring.coe_add,Subring.coe_one,Subring.coe_pow,
    h.coord 12 (by decide) (by decide),show up 12 = 1 by decide,pow_one]
  calc
    _ = 24*(e.val^2*(y 43).val)*(x 5^2+x 12^2) := by
      conv_lhs => enter [2,1,1]; rw [← one_pow 2,← hp]
      ring
    _ = 1 := hg

end Weighted
end QS.IndependentClock.Pole
