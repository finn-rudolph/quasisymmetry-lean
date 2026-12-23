module

public import QS.Proofs.AlgSignedLimitResidue
public import QS.Proofs.AlgSignedLimitClock

/-! Transporting the algebraicity statement of the first quotient to
the copy of ℂ(K) in that quotient. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Polynomial

variable {V : ValuationSubring Germ} {k n p T U r z : Germ}
  {R : Type} [Field R] [Algebra ℂ R]
  {q : Collapse (localA k n p T U z) V (relative r) R} {K : R}

theorem embed_at (q : Collapse (localA k n p T U z) V (relative r) R) {y : Germ} (m : y ∈ alg k) :
    Image q y (embed q ⟨y,m⟩) := ⟨Local.baseIn m,rfl⟩

private theorem map_base {E : Type} [Field E] [Algebra ℂ E] {k : E}
    (f : IntermediateField.adjoin ℂ {k} →+* R)
    (hc : ∀ c : ℂ, f (algebraMap ℂ _ c) = algebraMap ℂ R c)
    (hk : f ⟨k,IntermediateField.subset_adjoin _ _ (Set.mem_singleton k)⟩ = K)
    (y : E) (hy : y ∈ IntermediateField.adjoin ℂ {k}) :
    f ⟨y,hy⟩ ∈ IntermediateField.adjoin ℂ {K} := by
  let U := IntermediateField.adjoin ℂ {k}
  let V := IntermediateField.adjoin ℂ {K}
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain rfl : y = k := hy
    rw [hk]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  | algebraMap c =>
    change f (algebraMap ℂ U c) ∈ V
    rw [hc]
    exact V.algebraMap_mem _
  | add x y hx hy h₁ h₂ =>
    have hm := add_mem h₁ h₂
    rw [←map_add] at hm
    exact hm
  | mul x y hx hy h₁ h₂ =>
    have hm := mul_mem h₁ h₂
    rw [←map_mul] at hm
    exact hm
  | inv x hx h₁ =>
    have hm := inv_mem h₁
    rw [←map_inv₀] at hm
    exact hm

private theorem tower {A B : Type} [Field A] [Field B] [Algebra A B]
    [Algebra.IsAlgebraic A B] (f : B →+* R) (L : IntermediateField ℂ R)
    (hl : ∀ y : A, f (algebraMap A B y) ∈ L)
    (y : R) (hy : ∃ P : B[X], P ≠ 0 ∧ eval₂ f y P = 0) :
    IsAlgebraic L y := by
  let b := f.comp (algebraMap A B)
  let t : A →+* L := b.codRestrict L hl
  have ha : ∃ P : A[X], P ≠ 0 ∧ eval₂ b y P = 0 := by
    let _ := f.toAlgebra
    let _ := b.toAlgebra
    let _ : IsScalarTower A B R := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hz : IsAlgebraic B y := by
      obtain ⟨P,hP,h₁⟩ := hy
      refine ⟨P,hP,?_⟩
      rw [aeval_def]
      exact h₁
    obtain ⟨P,hP,h₁⟩ := hz.restrictScalars A
    rw [aeval_def] at h₁
    exact ⟨P,hP,h₁⟩
  obtain ⟨P,hP,h₁⟩ := ha
  refine ⟨P.map t,(Polynomial.map_ne_zero_iff t.injective).mpr hP,?_⟩
  rw [aeval_def,eval₂_map]
  exact h₁

theorem embed_curve (ho : Over q) (hk : Image q k K) (ht : Transcendental ℂ k) : Curve K := by
  let b := (embed q).comp (algebraMap (base k) (alg k))
  have hb (y : Germ) (hy : y ∈ base k) : Image q y (b ⟨y,hy⟩) :=
    embed_at q (algebraMap (base k) (alg k) ⟨y,hy⟩).property
  have he : Transcendental ℂ K := by
    intro ha
    obtain ⟨c,hc⟩ := Fast.complex_of_algebraic ha
    have hm := (embed_at q (self_mem k)).unique hk
    have h₁ := (embed_at q (const_mem k c)).unique (Image.scalar q c)
    rw [hc] at h₁
    have hh : k = algebraMap ℂ Germ c :=
      congrArg Subtype.val ((embed q).injective (hm.trans h₁.symm))
    exact ht (hh.symm ▸ isAlgebraic_algebraMap c)
  refine ⟨he,?_⟩
  intro y
  refine tower (A := base k) (embed q) _ ?_ y (ho y)
  exact fun a => map_base b
    (fun c => (hb _ ((base k).algebraMap_mem c)).unique (Image.scalar q c))
    ((hb _ _).unique hk) a a.property


end

end QS.ParticularAlg.ConicEnd
