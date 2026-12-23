module

public import QS.Lib.ShellDirectionLift

/-! Homogeneity in the six slots, and graded division by H modulo
the jets. Only the integer Lie recurrence is used here. -/

@[expose] public section

namespace QS.IndependentClock.Shell.Direction

noncomputable section

open MvPolynomial Pole.Formula

theorem hom_X (i : Fin 6) : Hom (X i) (w i) := isWeightedHomogeneous_X ℚ w i

theorem hom_H : Hom H 1 := (hom_X 4).sub ((hom_X 0).add (hom_X 2))

private theorem hom_value (f : Term) {n} (h : Lie.homogeneous f n) :
    Hom (value (slots (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)) f) n := by
  induction f generalizing n with
  | c z =>
    rcases h with rfl | rfl
    · rw [value,Int.cast_zero]
      exact isWeightedHomogeneous_zero _ _ _
    rw [value,← map_intCast (C : ℚ →+* Poly)]
    exact isWeightedHomogeneous_C _ _
  | v i =>
    obtain ⟨hi,rfl⟩ := h
    simp only [Slice.coords,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hom_X 0
    · exact hom_X 1
    · exact hom_X 2
    · exact hom_X 3
    · exact hom_X 4
    exact hom_X 5
  | plus p q hp hq => exact (hp h.1).add (hq h.2)
  | times p q hp hq =>
    obtain ⟨a,b,rfl,ha,hb⟩ := h
    exact (hp ha).mul (hq hb)
  | sq p hp =>
    obtain ⟨a,rfl,ha⟩ := h
    rw [value,pow_two]
    exact (hp ha).mul (hp ha)

theorem shape_jet (n : ℕ) : Lie.homogeneous (Lie.jet n) (4+n) := by
  induction n with
  | zero => exact Lie.check (by decide +kernel)
  | succ n ih =>
    rw [Lie.jet,Function.iterate_succ_apply']
    exact Lie.shift _ ih

theorem hom_J (i : Fin 10) : Hom (J i) (4+i.val) := hom_value _ (shape_jet _)

theorem component {p g : Poly} {q : Fin 10 → Poly} (hp : Hom p 15)
    (he : p = g * H + ∑ i, q i * J i) :
    ∃ k, Hom k 14 ∧ ∃ r : Fin 10 → Poly, p = k * H + ∑ i, r i * J i := by
  let π := weightedHomogeneousComponent w (R := ℚ)
  refine ⟨π 14 g,weightedHomogeneousComponent_isWeightedHomogeneous 14 g,
    fun i => π (15-(4+i.val)) (q i),?_⟩
  have hh := congrArg (π 15) he
  have hJ (i : Fin 10) : π 15 (q i * J i) = π (15-(4+i.val)) (q i) * J i :=
    weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
      (n := 15) (f := q i) (hom_J i) (by omega)
  have hH := weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
    (n := 15) (f := g) hom_H (by decide)
  rw [show 15 - 1 = (14 : ℕ) by decide] at hH
  unfold π at hh
  rw [hp.weightedHomogeneousComponent_same,map_add,hH,map_sum] at hh
  unfold π at hJ
  simp_rw [hJ] at hh
  exact hh

end
end QS.IndependentClock.Shell.Direction
