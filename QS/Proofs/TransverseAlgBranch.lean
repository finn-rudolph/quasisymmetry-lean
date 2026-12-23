module

public import QS.Proofs.TransverseAlgEmbedding
public import QS.Proofs.TransverseAlgTableRows
public import QS.Proofs.TransverseAlgProjection
public import QS.Data.TransverseAlgEliminate
public import QS.Proofs.TransverseAlgRestriction
public import QS.Data.TransverseAlgTaylorSolve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exclusion of the graded fast branch. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F]

variable [Algebra ℂ F] [Algebra ℝ F] [IsScalarTower ℝ ℂ F] [CharZero F⸨X⸩]
  {w : Frame F} {c : Profile}

section

variable [CharZero F]

set_option maxHeartbeats 2000000 in -- regroup the two polynomial combinations of M and N
theorem Moments.book (m : Moments w c) (s : Initial w c) :
    Book c (w.u.coeff 1) (w.v.coeff 2) (w.u.coeff 3) (w.u.coeff 4) := by
  have m5r := m.m5_eq s
  have m7r := m.m7_eq s
  have n6r := m.n6_eq s
  refine ⟨m.n4_eq s,m5r,m.m6_eq s,?_,?_⟩
  · simp only [m5,m7,j7,map_div₀,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat,
      map_one] at m5r m7r ⊢
    linear_combination m7r - 8*w.v.coeff 2*m5r/3
  simp only [n6,l6,m7,m5,map_div₀,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat,
    map_one] at m5r m7r n6r ⊢
  linear_combination n6r - 32*m7r/15 - 16*w.v.coeff 2*m5r/15

/-- Use the logarithmic comparisons for the two possible profiles,
then the resultant of M₉ with the monic equation in Z. -/
theorem pair (h : Rows w c) :
    Pair (w.u.coeff 1) (w.v.coeff 2) (w.u.coeff 3) (w.u.coeff 4) := by
  have s := h.initial
  have m := h.moments s
  have b := m.book s
  obtain ⟨e,d⟩ := (b.second s).restrict
  have r := m.m9_eq s e
  rcases d with d|d
  · exact b.zero r e d
  exact b.other r e d

end

open QS.MomentField in
def Visit [CharZero LField] {z : Jet LField} (h : Correct z)
    (hc : IsDerivOn z.orbit z.D) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (_ : Algebra ℝ F) (_ : IsScalarTower ℝ ℂ F)
    (_ : CharZero F⸨X⸩) (w : Frame F) (O : Subalgebra ℂ F⸨X⸩),
    ∃ φ : z.orbit →ₐ[ℝ] F⸨X⸩, Maps φ (restriction h hc) (w.state z.c) ∧
      ∃ r θ, Projection w O r θ

theorem exclude (h : Rows w c) {O : Subalgebra ℂ F⸨X⸩}
    (a : Angular O (w.u.coeff 1) (w.v.coeff 2) (w.u.coeff 3)) : False := by
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  exact (pair h).excludes a

end

end QS.RankTransverse.V.Fast
