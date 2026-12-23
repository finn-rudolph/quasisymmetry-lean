module

public import QS.Lib.IndependentClockDimensionDoubleScale
public import QS.Lib.IndependentClockDimensionResidue
import Mathlib.Tactic.Ring

/-! Construct the point with two scales. The same packed checks now
give the compact formulas with the normal scale r as small parameter. -/

@[expose] public section

namespace QS.IndependentClock.Pole.Double

open ActiveClock ActiveClock.Polar ActiveClock.Packed

variable {K : Type*} [Field K] {D : Derivation ℤ K K} {R : Subring K}
  {x : ℕ → K} {e r E : R} {y : ℕ → R} {is : List ℕ}

def Available (e r : R) (x : ℕ → K) (i : ℕ) :=
  ∃ z : R, Relation e r x i z

theorem choose_point (h : ∀ i ∈ is, Available e r x i) : ∃ y, Point e r x y is := by
  classical
  have h₁ : ∀ i, ∃ z : R, i ∈ is → Relation e r x i z := by
    intro i
    by_cases hi : i ∈ is
    · obtain ⟨z,hz⟩ := h i hi
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hh => (hi hh).elim⟩
  choose y hy using h₁
  exact ⟨y,hy⟩

structure Start (e r E : R) (x : ℕ → K) : Prop where
  fact : e = r*E
  tilt : ∃ z : R, e.val*x 4 = r.val*z.val
  inv : e.val*x 5 = 1
  fixed : ∀ i ∈ fixedState, i ≠ 5 → i ≠ 12 → i ≠ 43 → i ≠ 4 → x i ∈ R
  t : e.val*x 12 ∈ R
  a : e.val*x 40 ∈ R
  b : e.val*x 41 ∈ R
  s : e.val^2*x 42 ∈ R
  g : x 5^2*x 43 ∈ R

namespace Start

variable (h : Start e r E x)
include h

theorem nz : e.val ≠ 0 := left_ne_zero_of_mul (h.inv.symm ▸ one_ne_zero)

theorem avail (i : ℕ) (hi : i ∈ ratesState) : Available e r x i := by
  simp only [ratesState,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (rfl | rfl | rfl) | hi
  · exact ⟨⟨_,h.a⟩,by simp [Relation,tag,up,down,grade]⟩
  · exact ⟨⟨_,h.b⟩,by simp [Relation,tag,up,down,grade]⟩
  · exact ⟨⟨_,h.s⟩,by simp [Relation,tag,up,down,grade]⟩
  by_cases hx : i = 4
  · subst i
    obtain ⟨z,hz⟩ := h.tilt
    exact ⟨z,by simpa [Relation,up,down,tag,grade] using hz⟩
  by_cases hp : i = 5
  · subst i
    exact ⟨1,by simp [Relation,tag,up,down,grade,h.inv]⟩
  by_cases ht : i = 12
  · subst i
    exact ⟨⟨_,h.t⟩,by simp [Relation,tag,up,down,grade]⟩
  by_cases hg : i = 43
  · subst i
    refine ⟨⟨_,h.g⟩,?_⟩
    unfold Relation
    rw [show tag 43 = 0 by decide,add_zero,pow_zero,mul_one,show up 43 = 0 by decide,pow_zero,one_mul]
    change x 43 = e.val^2*(x 5^2*x 43)
    rw [← mul_assoc,← mul_pow,h.inv,one_pow,one_mul]
  have h₀ : ∀ j ∈ fixedState, j ≠ 5 → j ≠ 12 → j ≠ 43 → up j = 0 ∧ down j = 0 :=
    by decide +kernel
  obtain ⟨hu,hd⟩ := h₀ i hi hp ht hg
  exact ⟨⟨_,h.fixed i hi hp ht hg hx⟩,by simp [Relation,tag,hx,hu,hd]⟩

theorem pivot (z : Orbit x D) (i : ℕ) (hi : i ∈ pivotState) : Available e r x i := by
  obtain ⟨y,hy⟩ := choose_point h.avail
  simp only [pivotState,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (rfl | rfl) | hi
  · obtain ⟨u,hu⟩ := layers (n := 1) h.nz h.fact hy flow_support.1 checkL
    rw [z.L_val L_ok] at hu
    refine ⟨?_,?_⟩
    case refine_2 =>
      unfold Relation
      simp only [show down 44 = 0 by decide,show tag 44 = 0 by decide,add_zero,pow_zero,one_mul]
      exact hu
  · obtain ⟨u,hu⟩ := layers (n := 2) h.nz h.fact hy flow_support.2.1 checkB
    rw [z.B_val B_ok] at hu
    refine ⟨?_,?_⟩
    case refine_2 =>
      unfold Relation
      simp only [show down 45 = 0 by decide,show tag 45 = 0 by decide,add_zero,pow_zero,one_mul]
      exact hu
  exact h.avail i hi

theorem point (z : Orbit x D) : ∃ y, Point e r x y quadState := by
  apply choose_point
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · obtain ⟨y,hy⟩ := choose_point (h.pivot z)
    obtain ⟨u,hu⟩ := layers (n := 2) h.nz h.fact hy flow_support.2.2.2.2 checkDL
    rw [z.DL_val] at hu
    refine ⟨?_,?_⟩
    case refine_2 =>
      unfold Relation
      simp only [show down 46 = 0 by decide,show tag 46 = 0 by decide,add_zero,pow_zero,one_mul]
      exact hu
  exact h.pivot z i hi

end Start

namespace Point

variable (h : Point e r x y quadState)
include h

theorem pivot : Point e r x y pivotState := fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem rates : Point e r x y ratesState :=
  fun i hi => h.pivot i (List.mem_append.mpr (Or.inr hi))

theorem coord (i : ℕ) (hi : i ∈ quadState) (hg : i ≠ 43) :
    i ≠ 4 → other i = 0 → (adjust E y i).val = e.val ^ up i*x i := by
  intro hx hu
  simpa [Relation,down,hg,tag,hx,adjust,hu] using Eq.symm (h i hi)

theorem plain (i : ℕ) (hi : i ∈ quadState) (hg : i ≠ 43) (hu : up i = 0) :
    i ≠ 4 → other i = 0 → (adjust E y i).val = x i := by
  intro hx ho
  rw [h.coord i hi hg hx ho,hu,pow_zero,one_mul]

theorem one (hp : e.val*x 5 = 1) : adjust E y 5 = 1 := by
  apply Subtype.ext
  rw [h.coord 5 (by decide) (by decide) (by decide) (by decide),show up 5 = 1 by decide,pow_one,hp]
  rfl

theorem guard (z : Orbit x D) (hp : e.val*x 5 = 1) :
    24*((1+adjust E y 12^2)*adjust E y 43) = 1 := by
  have hh := h 43 (by decide)
  unfold Relation at hh
  rw [show tag 43 = 0 by decide,add_zero,pow_zero,mul_one,show up 43 = 0 by decide,show down 43 = 2 by decide,pow_zero,one_mul] at hh
  have hg := z.guard
  rw [hh] at hg
  apply Subtype.ext
  simp only [Subring.coe_mul,show (24:R).val = (24:K) from map_ofNat R.subtype 24,Subring.coe_add,Subring.coe_one,Subring.coe_pow,
    h.coord 12 (by decide) (by decide) (by decide) (by decide),show up 12 = 1 by decide,pow_one]
  rw [show adjust E y 43 = y 43 by simp [adjust,other]]
  calc
    _ = 24*(e.val^2*(y 43).val)*(x 5^2+x 12^2) := by
      conv_lhs => enter [2,1,1]; rw [← one_pow 2,← hp]
      ring
    _ = 1 := hg

variable (z : Orbit x D) (hp : e.val*x 5 = 1) (hf : e = r*E)
include z hp hf

theorem expansions : Formula.Input r (adjust E y) := by
  have hn : e.val ≠ 0 := left_ne_zero_of_mul (by rw [hp]; exact one_ne_zero)
  refine ⟨h.one hp,h.guard z hp,?_,?_,?_,?_,?_⟩
  · apply Subtype.ext
    change (adjust E y 0).val*(adjust E y 1).val = 1
    rw [h.plain 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      h.plain 1 (by decide) (by decide) (by decide) (by decide) (by decide),z.model.guard_k]
  · obtain ⟨u,hu⟩ := layers (n := 1) hn hf h.rates flow_support.1 checkL
    rw [z.L_val L_ok] at hu
    exact ⟨u,Subtype.ext ((h.coord 44 (by decide) (by decide) (by decide) (by decide)).trans hu)⟩
  · obtain ⟨u,hu⟩ := layers (n := 2) hn hf h.rates flow_support.2.1 checkB
    rw [z.B_val B_ok] at hu
    exact ⟨u,Subtype.ext ((h.coord 45 (by decide) (by decide) (by decide) (by decide)).trans hu)⟩
  · obtain ⟨u,hu⟩ := layers (n := 2) hn hf h.pivot flow_support.2.2.2.2 checkDL
    rw [z.DL_val] at hu
    exact ⟨u,Subtype.ext ((h.coord 46 (by decide) (by decide) (by decide) (by decide)).trans hu)⟩
  · obtain ⟨u,hu⟩ := layers (n := 5) hn hf h M_support checkM
    rw [z.M_eq,mul_zero] at hu
    exact ⟨u,Subtype.ext hu⟩

end Point
end QS.IndependentClock.Pole.Double
