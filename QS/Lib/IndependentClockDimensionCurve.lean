module

public import QS.Lib.IndependentClockDimensionRotation
public import QS.Lib.IndependentClockDimensionDegree
public import QS.Lib.ActiveClockFieldTilt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The free conic. Every transcendental element is a curve parameter.
The coefficient of p in a linear relation over an algebraic extension
of the base must vanish. -/

@[expose] public section

namespace QS.IndependentClock.Conic

open ActiveClock ActiveClock.LogOrder MomentField MomentField.Puiseux IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] {E R : IntermediateField ℝ K}
  {p y z a b c : K}

noncomputable def field (E : IntermediateField ℝ K) (p y : K) :=
  adjoin ℝ (insert y (insert p (E : Set K)))

structure Free (E R : IntermediateField ℝ K) (p y : K) : Prop where
  eq : R = field E p y
  trans : Transcendental E p
  norm : p^2+y^2 ∈ E
  ne : p^2+y^2 ≠ 0

namespace Free

variable (f : Free E R p y)
include f

theorem le : E ≤ R := by
  rw [f.eq]
  exact (Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans (subset_adjoin _ _))

theorem pm : p ∈ R := by
  rw [f.eq]
  exact subset_adjoin ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem ym : y ∈ R := by
  rw [f.eq]
  exact subset_adjoin ℝ _ (Set.mem_insert _ _)

theorem yfree : Transcendental E y := by
  intro hy
  apply f.trans
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  simpa using (algebraic_of_mem f.norm).sub (hy.pow 2)

theorem pn : p ≠ 0 := by
  intro h
  apply f.trans
  rw [h]; exact algebraic_of_mem (zero_mem _)

theorem yn : y ≠ 0 := by
  intro h
  apply f.yfree
  rw [h]; exact algebraic_of_mem (zero_mem _)

theorem algebraic {L : IntermediateField ℝ K} (hl : ∀ z ∈ E, IsAlgebraic L z)
    (hp : IsAlgebraic L p) : ∀ z ∈ R, IsAlgebraic L z := by
  rw [f.eq]
  apply algebraic_adjoin_le
  rintro _ (rfl | rfl | h)
  · apply IsAlgebraic.of_pow (by decide : 0 < 2)
    simpa using (hl _ f.norm).sub (hp.pow 2)
  · exact hp
  · exact hl _ h

theorem parameter (hz : z ∈ R) (ht : Transcendental E z) :
    ∀ u ∈ R, IsAlgebraic (Extension E z) u := by
  have hal : IsAlgebraic (Extension E p) z :=
    f.algebraic (fun _ hu => algebraic_of_mem (base_le hu)) (algebraic_of_mem variable_mem) _ hz
  have he : Transcendental (adjoin ℝ (E : Set K)) z := by rwa [adjoin_self]
  have hp : IsAlgebraic (Extension E z) p := algebraic_exchange he hal
  exact f.algebraic (fun _ hu => algebraic_of_mem (base_le hu)) hp

theorem no_line [CharZero K] (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E)
    (he : a*p = b*y+c) : a = 0 := by
  by_contra hn
  have h := Deg.quad_zero f.yfree (E.add_mem (pow_mem hb 2) (pow_mem ha 2))
    (E.mul_mem (E.mul_mem (ofNat_mem _ 2) hb) hc)
    (E.sub_mem (pow_mem hc 2) (E.mul_mem (pow_mem ha 2) f.norm))
    (by linear_combination -(a*p+b*y+c)*he)
  have h₁ : b ≠ 0 := by
    intro h0
    have h' := h.1
    rw [h0, zero_pow (by decide : 2 ≠ 0), zero_add] at h'
    exact pow_ne_zero _ hn h'
  have h₂ := (mul_eq_zero.mp h.2.1).resolve_left (mul_ne_zero two_ne_zero h₁)
  have h₃ := h.2.2
  rw [h₂, zero_pow (by decide : 2 ≠ 0), zero_sub, neg_eq_zero] at h₃
  exact mul_ne_zero (pow_ne_zero _ hn) f.ne h₃

theorem p_coeff [CharZero K] {u v r : K}
    (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) (hu : u ∈ E) (hv : v ∈ E)
    (hr : IsAlgebraic E r) (he : (u*y+v)*r = a*p+b*y+c) : a = 0 := by
  let L := Extension E r
  have h : ∀ t ∈ L, IsAlgebraic E t := by
    apply algebraic_adjoin_le
    rintro _ (rfl | h)
    · exact hr
    · exact algebraic_of_mem h
  have f' : Free L (field L p y) p y :=
    ⟨rfl, fun h' => f.trans (algebraic_descend h h'), base_le f.norm, f.ne⟩
  have hl : E ≤ L := base_le
  have hm : r ∈ L := variable_mem
  exact f'.no_line (hl ha) (L.sub_mem (L.mul_mem (hl hu) hm) (hl hb))
    (L.sub_mem (L.mul_mem (hl hv) hm) (hl hc)) (by linear_combination -he)

theorem rotation [CharZero K] {D : K → K} (h : IsDerivOn R D)
    (hc : ∀ x ∈ E, D x ∈ E) (ha : a ∈ E) (hz : z ∈ R)
    (hp : D p = a*p-z*y) (hy : D y = a*y+z*p)
    (hb : b ∈ E) (hc' : c ∈ E) (he : D (D z) = b*D z+c*z) : IsAlgebraic E z := by
  by_contra ht
  have h' : Rotation.Curve E R D z :=
    ⟨f.le, hz, f.parameter hz ht, ⟨hc, fun _ hu _ hv => h.add _ (f.le hu) _ (f.le hv),
      fun _ hu _ hv => h.mul _ (f.le hu) _ (f.le hv), h.const⟩, h.add, h.mul, h.const⟩
  exact Rotation.impossible h' hb hc' (h.mem _ hz) he ha f.pm f.ym f.pn f.yn hp hy ht

end Free
end QS.IndependentClock.Conic
