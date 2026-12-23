module

public import QS.Lib.IndependentClockDimensionMotion
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import QS.Lib.MomentFieldValuationPole

/-! The auxiliary variable lives in a rational function field.
Restrict the resulting order and moving direction to the original
field before introducing differential equations. -/

public section

namespace QS.IndependentClock.Slice

open ActiveClock ActiveClock.LogOrder MomentField IntermediateField Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra ℝ K] [Algebra ℝ L]
  {B : IntermediateField ℝ K} {o : L → ℚ} {g a : K} {l : List K}
  (φ : K →ₐ[ℝ] L)

theorem Over.map (ha : Over B (o ∘ φ) a) : Over (B.map φ) o (φ a) := by
  obtain ⟨q,hq,h⟩ := ha
  let i := (equivMap B φ).toRingEquiv.toRingHom
  have hi : (algebraMap (B.map φ) L).comp i = φ.toRingHom.comp (algebraMap B K) := rfl
  refine ⟨q.map i,(Polynomial.map_ne_zero_iff i.injective).mpr hq,?_⟩
  change Higher o (aeval (φ.toRingHom a) (q.map i)) 0
  rw [← map_aeval_eq_aeval_map hi]
  exact h.imp_left fun he => by rw [he,map_zero]

theorem Moving.pull (m : Moving (B.map φ) o (φ g) (l.map φ)) :
    Moving B (o ∘ φ) g l := by
  refine ⟨⟨?_,?_⟩,?_,m.pole,?_⟩
  · intro u v hu hv
    simp only [Function.comp_apply,map_mul]
    exact m.order.mul _ _ ((map_ne_zero φ).mpr hu) ((map_ne_zero φ).mpr hv)
  · intro u v hu hv hw
    simp only [Function.comp_apply,map_add]
    exact m.order.add _ _ ((map_ne_zero φ).mpr hu) ((map_ne_zero φ).mpr hv)
      (by rw [← map_add]; exact (map_ne_zero φ).mpr hw)
  · exact fun y hy hn => m.unit _ ⟨y,hy,rfl⟩ ((map_ne_zero φ).mpr hn)
  intro r hr hn hr' hb ha
  apply m.varies (φ r) (List.mem_map_of_mem hr) ((map_ne_zero φ).mpr hn) hr'
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact (hb u hu).imp_left fun he => by rw [he,map_zero]
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  rw [← map_div₀]
  exact (ha u hu).map φ

theorem extended (hg : Transcendental B g) (ha : Transcendental (Extension B g) a)
    (l : List K) {z : L} (hz : Transcendental φ.fieldRange z) :
    ∃ o, Moving B o g (a::l) := by
  let A := B.map φ
  let E := φ.fieldRange
  have hle : A ≤ E := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  have hg' : Transcendental A (φ g) :=
    hg.ringHom_of_comp_eq (equivMap B φ) φ (equivMap B φ).surjective φ.injective rfl
  have h₁ : Extension A (φ g) ≤ (Extension B g).map φ := by
    apply adjoin_le_iff.mpr
    rintro _ (rfl | ⟨x,hx,rfl⟩)
    · exact ⟨_,variable_mem,rfl⟩
    exact ⟨x,base_le hx,rfl⟩
  have ha' : Transcendental (Extension A (φ g)) (φ a) := by
    let he := equivMap (Extension B g) φ
    exact fun h => ha.ringHom_of_comp_eq he φ he.surjective φ.injective rfl (algebraic_mono h₁ h)
  have hh : ∀ u ∈ l.map φ, u ∈ E := by
    intro u hu
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
    exact ⟨v,rfl⟩
  have hf := free_norm hle hg' ⟨_,rfl⟩ hz ⟨_,rfl⟩ hh ha'
  obtain ⟨o,ho,hc,hg₀⟩ := exists_isOrder_pole hf
  let F := Extension (Extension A z) (horner z⁻¹ (φ a :: l.map φ))
  have hu : ∀ y ∈ F, y ≠ 0 → o y = 0 :=
    fun y hy hn => hc ⟨y,hy⟩ (fun h => hn (congrArg Subtype.val h))
  have hz' : Transcendental A z⁻¹ :=
    fun h => hz (algebraic_mono hle (IsAlgebraic.inv_iff.mp h))
  have hl : Extension A z⁻¹ ≤ Extension A z := adjoin_le_iff.mpr
    (Set.insert_subset (inv_mem variable_mem) base_le)
  refine ⟨o ∘ φ, Moving.pull φ ?_⟩
  rw [List.map_cons]
  exact motion ho (fun _ h => hu _ (base_le (base_le h))) hz'
    (fun _ h => hu _ (base_le (hl h)))
    (or_iff_not_imp_left.mpr fun hn => (hu _ variable_mem hn).ge) hg₀

theorem generic (hg : Transcendental B g) (ha : Transcendental (Extension B g) a)
    (l : List K) : ∃ o, Moving B o g (a::l) := by
  let f := IsScalarTower.toAlgHom ℝ K (RatFunc K)
  have ht : Transcendental f.fieldRange (RatFunc.X : RatFunc K) :=
    (RatFunc.transcendental_X (K := K)).ringHom_of_comp_eq f.equivFieldRange
      (RingHom.id _) f.equivFieldRange.surjective Function.injective_id rfl
  exact extended f hg ha l ht

end QS.IndependentClock.Slice
