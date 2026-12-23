module

public import QS.Lib.IndependentClockDimensionRefine

/-! Extend a partial specialization across a transcendental
coordinate. When the last coordinate has transcendental residue
the specialization extends further to a dominating valuation ring. -/

public section

namespace QS.IndependentClock.Refine

open ActiveClock MomentField Polynomial

variable {K : Type*} [Field K] {R S : Subring K} {o : K → ℚ} {z : K}

theorem extend (f : R →+* K) (a : K) (hz : Transcendental R z) :
    ∃ (T : Subring K) (g : T →+* K) (h : R ≤ T) (u : T), u.val = z ∧ g u = a ∧
      (∀ x : R, g (Subring.inclusion h x) = f x) ∧
      ∀ x : T, ∃ q : R[X], aeval z q = x.val := by
  let φ : R[X] →ₐ[R] K := aeval z
  let e := AlgEquiv.ofInjective φ (transcendental_iff_injective.mp hz)
  let T := φ.range.toSubring
  let g : T →+* K := (eval₂RingHom f a).comp e.symm.toAlgHom.toRingHom
  have h : R ≤ T := fun x hx => ⟨C ⟨x,hx⟩,aeval_C _ _⟩
  have hg (q : R[X]) : g (e q) = eval₂ f a q := by
    change eval₂ f a (e.symm (e q)) = _
    rw [e.symm_apply_apply]
  refine ⟨T,g,h,e X,aeval_X _,?_,?_,fun x => x.property⟩
  · rw [hg,eval₂_X]
  intro x
  have hh : Subring.inclusion h x = (e (C x) : T) :=
    Subtype.ext (aeval_C z x).symm
  rw [hh,hg,eval₂_C]

theorem into {T : Subring K} (h : R ≤ S) (hz : z ∈ S)
    (hh : ∀ x : T, ∃ q : R[X], aeval z q = x.val) : T ≤ S := by
  intro x hx
  obtain ⟨q,hq⟩ := hh ⟨x,hx⟩
  change aeval z q = x at hq
  rw [← hq]
  clear hq
  induction q using Polynomial.induction_on' with
  | add _ _ ha hb => rw [map_add];exact S.add_mem ha hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    exact S.mul_mem (h a.property) (pow_mem hz _)

variable [Algebra ℝ K] {B : IntermediateField ℝ K}

theorem independent (hl : R ≤ B.toSubfield.toSubring) (hz : ¬Slice.Over B o z)
    (q : R[X]) (hq : Higher o (aeval z q) 0) : q = 0 := by
  let i : R →+* B := Subring.inclusion hl
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun t : B => t.val) h)
  by_contra hn
  apply hz
  refine ⟨q.map i,fun he => hn (Polynomial.map_injective i hi (he.trans
    (Polynomial.map_zero i).symm)),?_⟩
  have hh : (algebraMap B K).comp i = (RingHom.id K).comp (algebraMap R K) := rfl
  have he := map_aeval_eq_aeval_map hh q z
  simp only [RingHom.id_apply] at he
  rw [← he];exact hq

theorem last (ho : IsOrder o) (hc : ∀ y ∈ B, y ≠ 0 → o y = 0)
    (hl : R ≤ B.toSubfield.toSubring) (hz : ¬Slice.Over B o z) (hb : OrdGe o z 0)
    (f : R →+* K) :
    ∃ V : ValuationSubring K, R ≤ V.toSubring ∧
      (∀ u : R, f u = 0 → u.val ∈ V.nonunits) ∧ (z-1 ∈ V.nonunits) ∧
      (∀ a, Higher o a 0 → a ∈ V.nonunits) := by
  have ht : Transcendental R z := by
    rintro ⟨q,hq,hq'⟩
    exact hq (independent hl hz q (.inl hq'))
  obtain ⟨T,g,h,u,hu,hu',hf,hh⟩ := extend f 1 ht
  have ht' : Good T o := by
    constructor
    · intro x
      obtain ⟨q,hq⟩ := hh x
      rw [← hq]
      have hw : R ≤ (Slice.flat ho).ring :=
        fun _ hx => ⟨by trivial,or_iff_not_imp_left.mpr fun hn => (hc _ (hl hx) hn).ge⟩
      have hT := into hw (z := z) ⟨by trivial,hb⟩ hh
      rw [hq]
      exact (hT x.property).2
    intro x hx
    obtain ⟨q,hq⟩ := hh x
    rw [← hq] at hx
    rw [independent hl hz q hx,map_zero] at hq
    exact Subtype.ext hq.symm
  obtain ⟨V,hv,hk,hs⟩ := ht'.refine_place ho g
  refine ⟨V,h.trans hv,fun x hx => hk (Subring.inclusion h x) (by rw [hf,hx]),?_,hs⟩
  have hz' := hk (u-1) (by rw [map_sub,hu',map_one,sub_self])
  rw [← hu];exact hz'

end QS.IndependentClock.Refine
