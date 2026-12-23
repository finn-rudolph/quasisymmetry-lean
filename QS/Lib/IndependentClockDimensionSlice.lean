module

public import QS.Lib.IndependentClockDimensionSpecialization
import QS.Lib.MomentFieldValuationPole

/-! A generic linear section of a pole divisor. Use a formal parameter
z, and a polynomial in 1/z whose constant coefficient is free over
the norm field. This keeps the norm free over the section field. -/

@[expose] public section

namespace QS.IndependentClock.Slice

open ActiveClock ActiveClock.LogOrder MomentField IntermediateField

noncomputable section

def horner {R : Type*} [CommRing R] (t : R) : List R → R
  | [] => 0
  | a :: l => a+t*horner t l

variable {K : Type*} [Field K] [Algebra ℝ K] {E B : IntermediateField ℝ K}
  {o : K → ℚ} {z a g : K} {l : List K}

theorem flat (h : IsOrder o) : Disk (⊤ : IntermediateField ℝ K) 0 o :=
  ⟨h,fun _ _ => trivial,fun _ _ _ => .zero _⟩

omit [Algebra ℝ K] in
theorem horner_mem (S : Subring K) {t : K} (ht : t ∈ S)
    (h : ∀ u ∈ l, u ∈ S) : horner t l ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons a l ih =>
    exact S.add_mem (h _ List.mem_cons_self)
      (S.mul_mem ht (ih fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem section_free (hl : B ≤ E) (hz : Transcendental E z) (ha : a ∈ E)
    (hh : ∀ u ∈ l, u ∈ E) (ht : Transcendental B a) :
    Transcendental (Extension B z) (horner z⁻¹ (a::l)) := by
  obtain ⟨o,ho,hc,hz'⟩ := exists_isOrder_pole hz
  let p := flat ho
  have e : Disk.Center p E := by
    refine ⟨le_top,?_⟩
    exact fun y hy hn => hc ⟨y,hy⟩ (fun h => hn (congrArg Subtype.val h))
  have b : Disk.Center p B := ⟨le_top,fun y hy => e.unit _ (hl hy)⟩
  obtain ⟨L,_,π,_,_,hk,_⟩ := p.residue
  have hn : z ≠ 0 := fun he => hz (he.symm ▸ algebraic_of_mem E.zero_mem)
  have he : Higher o z⁻¹ 0 := Or.inr (by rw [ho.inv hn,hz']; norm_num)
  let t : p.ring := ⟨_,by trivial,he.ge⟩
  let u : p.ring := ⟨_,horner_mem p.ring (t.property : z⁻¹ ∈ p.ring)
    (fun x hx => (e.lift ⟨_,hh x hx⟩).property)⟩
  let φ := π.comp e.lift
  let := (π.comp b.lift).toAlgebra
  let i := RingHom.id B
  let := (inclusion hl).toRingHom.toAlgebra
  have h₁ : Transcendental B (⟨a,ha⟩ : E) :=
    Transcendental.of_ringHom_of_comp_eq i E.val ht Function.injective_id rfl
  have h₂ : Transcendental B (φ ⟨a,ha⟩) :=
    h₁.ringHom_of_comp_eq i φ Function.surjective_id φ.injective rfl
  intro h
  have hx := b.algebraic i (π := π) (a := e.lift ⟨a,ha⟩+t*u) rfl hk hn hz' h
  rw [map_add,map_mul,(hk t).mpr he,zero_mul,add_zero] at hx
  exact h₂ hx

theorem extend_trans (ht : Transcendental B a)
    (hz : Transcendental (Extension B a) z) :
    Transcendental (Extension B z) a := by
  intro h
  exact hz (algebraic_exchange (S := (B : Set K)) (by rwa [adjoin_self]) h)

theorem swap (B : IntermediateField ℝ K) (y z : K) :
    Extension (Extension B y) z = Extension (Extension B z) y := by
  have h (x u : K) : Extension (Extension B x) u ≤ Extension (Extension B u) x := by
    apply adjoin_le_iff.mpr
    apply Set.insert_subset
    · exact base_le variable_mem
    exact (show Extension B x ≤ Extension (Extension B u) x from adjoin_le_iff.mpr
      (Set.insert_subset variable_mem (base_le.trans base_le)))
  exact le_antisymm (h y z) (h z y)

theorem free_norm (hl : B ≤ E) (hg : Transcendental B g) (hm : g ∈ E)
    (hz : Transcendental E z) (ha : a ∈ E) (hh : ∀ u ∈ l, u ∈ E)
    (ht : Transcendental (Extension B g) a) :
    Transcendental (Extension (Extension B z) (horner z⁻¹ (a::l))) g := by
  have hle : Extension B g ≤ E := adjoin_le_iff.mpr (Set.insert_subset hm hl)
  apply extend_trans (extend_trans hg (fun h => hz (algebraic_mono hle h)))
  rw [swap B z g]
  exact section_free hle hz ha hh ht

end
end QS.IndependentClock.Slice
