module

public import QS.Lib.IndependentClockDimensionSpecialization
public import QS.Lib.IndependentClockDimensionHorizon

/-! Euler order on the residue field of a disk over a simple
extension of a fixed field. -/

public section

namespace QS.IndependentClock.Disk.Center

open ActiveClock ActiveClock.LogOrder MomentField IntermediateField

variable {K L : Type*} [Field K] [Algebra ℝ K] [Field L] {o : K → ℚ}
  {F B E : IntermediateField ℝ K} {D : Derivation ℤ K K}
  {p : Disk F D o} {π : p.ring →+* L} {z k : K}

private theorem push [Algebra ℝ L] (g : B →ₐ[ℝ] L) (hle : E ≤ B)
    (hB : B ≤ Extension E k) (hk : k ∈ B) :
    ∃ ι : B →+* Extension (g.comp (inclusion hle)).fieldRange (g ⟨k,hk⟩),
      ∀ y, (ι y).val = g y := by
  let f := g.comp (inclusion hle)
  let A := Extension f.fieldRange (g ⟨k,hk⟩)
  have hm : B ≤ (A.comap g).map B.val := by
    refine hB.trans (adjoin_le_iff.mpr ?_)
    rintro u (rfl | hu)
    · exact ⟨⟨_,hk⟩,variable_mem,rfl⟩
    exact ⟨⟨_,hle hu⟩,base_le (show f ⟨u,hu⟩ ∈ f.fieldRange from ⟨_,rfl⟩),rfl⟩
  have hmem (y : B) : g y ∈ A := by
    obtain ⟨w,hw,he⟩ := hm y.property
    have he' : w = y := Subtype.ext he
    rw [← he']
    exact hw
  let ι : B →+* A := {
    toFun := fun y => ⟨g y,hmem y⟩
    map_one' := Subtype.ext (map_one g)
    map_zero' := Subtype.ext (map_zero g)
    map_mul' := fun _ _ => Subtype.ext (map_mul g _ _)
    map_add' := fun _ _ => Subtype.ext (map_add g _ _) }
  exact ⟨ι,fun _ => rfl⟩

theorem transfer [CharZero L] (c : Center p B)
    (hs : Function.Surjective π) (hπ : ∀ a, π a = 0 ↔ Higher o a.val 0)
    (hz : z ≠ 0) (ho : o z = -1)
    (ha : ∀ x ∈ F, IsAlgebraic (Extension B z) x)
    (hle : E ≤ B) (hB : B ≤ Extension E k) (hk : k ∈ B) (ht : Transcendental E k)
    {δ : Derivation ℤ L L}
    (hd : δ (π (c.lift ⟨k,hk⟩)) = π (c.lift ⟨k,hk⟩))
    (he : ∀ y : E, δ (π (c.lift (inclusion hle y))) = 0) :
    ∃ o, AtPole.Horizon δ o := by
  let φ := π.comp c.lift
  let := (φ.comp (algebraMap ℝ B)).toAlgebra
  let g : B →ₐ[ℝ] L := { φ with commutes' := fun _ => rfl }
  let f := g.comp (inclusion hle)
  let kb : B := ⟨k,hk⟩
  let := (inclusion hle).toRingHom.toAlgebra
  have ht' : Transcendental E kb :=
    Transcendental.of_ringHom_of_comp_eq (RingHom.id E) B.val ht Function.injective_id rfl
  have ht'' : Transcendental f.fieldRange (g kb) :=
    ht'.ringHom_of_comp_eq f.equivFieldRange g f.equivFieldRange.surjective g.injective rfl
  refine AtPole.horizon ht'' hd ?_ ?_
  · rintro _ ⟨y,rfl⟩
    exact he y
  obtain ⟨ι,hι⟩ := push g hle hB hk
  intro a
  obtain ⟨u,rfl⟩ := hs a
  exact c.algebraic ι (RingHom.ext hι) hπ hz ho (ha u.val (p.ring_mem u))

end QS.IndependentClock.Disk.Center
