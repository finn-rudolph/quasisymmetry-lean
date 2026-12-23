module

public import QS.Lib.MomentFieldOrder
public import QS.Lib.MomentFieldDeriv
public import QS.Lib.MomentFieldPuiseuxPlace
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Algebra.Shrink
import QS.Lib.MomentFieldCoefSeries
import QS.Lib.MomentFieldCoefAssemble
import QS.Lib.MomentFieldCoefHensel
import QS.Lib.MomentFieldPuiseuxCoords
import QS.Lib.MomentFieldPuiseuxCore
import QS.Lib.MomentFieldPuiseuxExtend
import QS.Lib.MomentFieldPuiseuxLocal
import QS.Lib.MomentFieldValuationGeneral
import QS.Lib.MomentFieldValuationBridge
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The data at a place over `z = ∞` in the algebraic closure

For `exists_puiseux_coef` (`MomentFieldDependenceSeries`). Everything `puiseux_coef_of_data`
(`MomentFieldCoefAssemble`) needs, in `Ω = AlgebraicClosure K` with an extension of `ord`
(`exists_isOrder_extend_general`), `k = ℝ(i, r)`, `C = k̄` (the elements of `Ω` algebraic
over `k`, `algClosure`):

* `exists_derivOn_algClosure`: a derivation `d` of `k` extends to `k̄` by the minimal-polynomial
  formula `d x = -Σ d(mₙ) xⁿ / m'(x)` (no choice of an extension: additivity and the Leibniz rule
  are checked on `k(a, b)`, where `exists_derivOn_finset` provides an extension, which the
  formula must equal).
* `small_algClosure`: `k̄` is small (`#k̄ ≤ 𝔠`), so `Shrink k̄ : Type` is the coefficient field.
* `puiseux_coef_unfolded`: the conclusion of `exists_puiseux_coef` with `IsSeriesCoef` written
  out. Residues on `E = k̄(t, φ S)` come from `exists_residue_core` (for `e · ord`,
  `w = t⁻¹`), the derivations `D_r` (`i ↦ 0`, `r ↦ 1`, `t ↦ 0`) and `θ` (`k̄ ↦ 0`, `t ↦ -t/e`)
  from the derivation extension lemmas, and the order bounds from `ordGe_derivOn_core` applied
  element by element (`k̄(t⁻¹, f)` for each `f ∈ E`). The ramification `e` and the root `t`
  (`tᵉ z = 1`, all orders on `k̄(t, φ S)` in `(1/e) ℤ`) come from `exists_unramified_root`
  (`MomentFieldCoefHensel`).
-/

@[expose] public section

namespace QS.MomentField.CoefSeries

open Polynomial Puiseux

section Formula

variable {K : Type*} [Field K] [Algebra ℝ K]

theorem coeffDeriv_congr {L : IntermediateField ℝ K} {d₁ d₂ : K → K}
    (h : ∀ c ∈ L, d₁ c = d₂ c) (x : K) (p : L[X]) : coeffDeriv d₁ x p = coeffDeriv d₂ x p := by
  unfold coeffDeriv
  simp only [Polynomial.sum_def]
  exact Finset.sum_congr rfl fun n _ => by rw [h _ (p.coeff n).2]

/-- Every derivation extending `d` along an algebraic element is given by the formula. -/
theorem derivOn_eq_formula [CharZero K] {k M : IntermediateField ℝ K} (hkM : k ≤ M)
    {d d₁ : K → K} (hd₁ : IsDerivOn M d₁) (h : ∀ c ∈ k, d₁ c = d c) {x : K} (hxM : x ∈ M)
    (hx : IsAlgebraic k x) :
    d₁ x = -coeffDeriv d x (minpoly k x) / aeval x (derivative (minpoly k x)) := by
  have hint := hx.isIntegral
  have hsep : (minpoly k x).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hm' := hsep.aeval_derivative_ne_zero (minpoly.aeval k x)
  have e := derivOn_aeval hd₁ hkM hxM (minpoly k x)
  rw [minpoly.aeval, hd₁.zero, coeffDeriv_congr h] at e
  rw [eq_div_iff hm']
  linear_combination -e

/-- **A derivation of `k` extends to `k̄`** (characteristic zero). -/
theorem exists_derivOn_algClosure [CharZero K] {k : IntermediateField ℝ K} {d : K → K}
    (hd : IsDerivOn k d) :
    ∃ d' : K → K, IsDerivOn (algClosure k) d' ∧ ∀ c ∈ k, d' c = d c := by
  classical
  set f : K → K := fun x => -coeffDeriv d x (minpoly k x) / aeval x (derivative (minpoly k x))
    with hfdef
  have hle : ∀ T : Finset K, (∀ c ∈ T, IsAlgebraic k c) →
      IntermediateField.adjoin ℝ ((T : Set K) ∪ k) ≤ algClosure k := by
    intro T hT
    rw [IntermediateField.adjoin_le_iff]
    rintro y (hy | hy)
    · exact mem_algClosure.mpr (hT y hy)
    · exact le_algClosure k hy
  have hkM : ∀ T : Finset K, k ≤ IntermediateField.adjoin ℝ ((T : Set K) ∪ k) := fun T x hx =>
    IntermediateField.subset_adjoin _ _ (Or.inr hx)
  -- on `k(T)` every extension is the formula
  have hloc : ∀ T : Finset K, (∀ c ∈ T, IsAlgebraic k c) → ∃ d₁ : K → K,
      IsDerivOn (IntermediateField.adjoin ℝ ((T : Set K) ∪ k)) d₁ ∧
        ∀ x ∈ IntermediateField.adjoin ℝ ((T : Set K) ∪ k), d₁ x = f x := by
    intro T hT
    obtain ⟨d₁, hd₁, h⟩ := exists_derivOn_finset le_rfl hd T hT
    exact ⟨d₁, hd₁, fun x hx => derivOn_eq_formula (hkM T) hd₁ h hx
      (mem_algClosure.mp (hle T hT hx))⟩
  have hpair : ∀ a ∈ algClosure k, ∀ b ∈ algClosure k, ∃ d₁ : K → K,
      IsDerivOn (IntermediateField.adjoin ℝ (({a, b} : Finset K) ∪ (k : Set K))) d₁ ∧
        (∀ x ∈ IntermediateField.adjoin ℝ (({a, b} : Finset K) ∪ (k : Set K)), d₁ x = f x) ∧
        a ∈ IntermediateField.adjoin ℝ (({a, b} : Finset K) ∪ (k : Set K)) ∧
        b ∈ IntermediateField.adjoin ℝ (({a, b} : Finset K) ∪ (k : Set K)) := by
    intro a ha b hb
    obtain ⟨d₁, hd₁, h⟩ := hloc {a, b} (by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact mem_algClosure.mp ha
      · exact mem_algClosure.mp hb)
    exact ⟨d₁, hd₁, h, IntermediateField.subset_adjoin _ _ (Or.inl (by simp)),
      IntermediateField.subset_adjoin _ _ (Or.inl (by simp))⟩
  have hfk : ∀ c ∈ k, f c = d c := fun c hc =>
    (derivOn_eq_formula le_rfl hd (fun _ _ => rfl) hc
      (by simpa using isAlgebraic_algebraMap (R := k) (A := K) ⟨c, hc⟩)).symm
  refine ⟨f, ⟨fun a ha => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_, fun c => ?_⟩, hfk⟩
  · obtain ⟨d₁, hd₁, h, haM, -⟩ := hpair a ha a ha
    rw [← h a haM]
    exact hle _ (by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hc
      rw [hc]
      exact mem_algClosure.mp ha) (hd₁.mem a haM)
  · obtain ⟨d₁, hd₁, h, haM, hbM⟩ := hpair a ha b hb
    rw [← h _ (add_mem haM hbM), ← h a haM, ← h b hbM]
    exact hd₁.add a haM b hbM
  · obtain ⟨d₁, hd₁, h, haM, hbM⟩ := hpair a ha b hb
    rw [← h _ (mul_mem haM hbM), ← h a haM, ← h b hbM]
    exact hd₁.mul a haM b hbM
  · rw [hfk _ (IntermediateField.algebraMap_mem k c)]
    exact hd.const c

end Formula

section Small

universe u

open Cardinal

/-- The relative algebraic closure of a finitely generated `ℝ(s)` is small. -/
theorem small_algClosure {Ω : Type u} [Field Ω] [Algebra ℝ Ω] {s : Set Ω} (hs : s.Finite) :
    Small.{0} (algClosure (IntermediateField.adjoin ℝ s)) := by
  set k := IntermediateField.adjoin ℝ s
  have hR : ℵ₀ ≤ Cardinal.lift.{u} #ℝ := aleph0_le_lift.mpr (aleph0_le_mk ℝ)
  have h1 : Cardinal.lift.{0} #k ≤ Cardinal.lift.{u} #ℝ := by
    refine (IntermediateField.lift_cardinalMk_adjoin_le ℝ s).trans ?_
    have hs' : Cardinal.lift.{0} #s ≤ Cardinal.lift.{u} #ℝ :=
      (lift_le_aleph0.mpr (mk_le_aleph0_iff.mpr hs.countable.to_subtype)).trans hR
    exact sup_le (sup_le le_rfl hs') hR
  have e : #(algClosure k) = #{x : Ω // IsAlgebraic k x} :=
    mk_congr (Equiv.subtypeEquivRight fun x => mem_algClosure)
  have h2 : Cardinal.lift.{0} #(algClosure k) ≤ Cardinal.lift.{u} #ℝ := by
    rw [e]
    have := Algebraic.cardinalMk_le_max k Ω
    calc Cardinal.lift.{0} #{x : Ω // IsAlgebraic k x}
        ≤ Cardinal.lift.{0} (max #k ℵ₀) := lift_le.mpr this
      _ = max (Cardinal.lift.{0} #k) ℵ₀ := by simp
      _ ≤ Cardinal.lift.{u} #ℝ := max_le h1 hR
  obtain ⟨f⟩ := lift_mk_le'.mp h2
  exact small_of_injective f.injective

end Small

section Helpers

variable {Ω : Type*} [Field Ω] [Algebra ℝ Ω]

/-- A positive multiple of an order is an order. -/
theorem isOrder_scale {ord : Ω → ℚ} (ho : IsOrder ord) {c : ℚ} (hc : 0 < c) :
    IsOrder (fun x => c * ord x) where
  mul a b ha hb := by
    rw [ho.mul a b ha hb]
    ring
  add a b ha hb hab := by
    have h := ho.add a b ha hb hab
    rcases min_cases (ord a) (ord b) with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1] at h
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h hc.le)
    · rw [h1] at h
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left h hc.le)

theorem adjoin_union_adjoin (A B : Set Ω) :
    IntermediateField.adjoin ℝ (A ∪ (IntermediateField.adjoin ℝ B : Set Ω)) =
      IntermediateField.adjoin ℝ (A ∪ B) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | hx)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl hx)
    · exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right hx
  · exact IntermediateField.adjoin.mono _ _ _
      (Set.union_subset_union_right _ (IntermediateField.subset_adjoin _ _))

theorem isDerivOn_restrict {E M : IntermediateField ℝ Ω} {d : Ω → Ω} (hd : IsDerivOn E d)
    (hME : M ≤ E) (hmem : ∀ a ∈ M, d a ∈ M) : IsDerivOn M d :=
  ⟨hmem, fun a ha b hb => hd.add a (hME ha) b (hME hb),
    fun a ha b hb => hd.mul a (hME ha) b (hME hb), hd.const⟩

theorem isAlgebraic_of_mem {B : IntermediateField ℝ Ω} {x : Ω} (hx : x ∈ B) : IsAlgebraic B x := by
  simpa using isAlgebraic_algebraMap (R := B) (A := Ω) ⟨x, hx⟩

/-- **Derivations do not lower orders on `E`**, element by element from `ordGe_derivOn_core` on
`C(w, f)`. -/
theorem ordGe_deriv_of_core [IsAlgClosed Ω] [CharZero Ω] {C E : IntermediateField ℝ Ω}
    {ord : Ω → ℚ} (ho : IsOrder ord) (hC : ∀ c ∈ C, c ≠ 0 → ord c = 0) {w : Ω}
    (hw : ord w = -1) (hw0 : w ≠ 0) (hCE : C ≤ E) (hwE : w ∈ E)
    (hEalg : ∀ g ∈ E, IsAlgebraic (IntermediateField.adjoin ℝ (insert w (C : Set Ω))) g)
    {d : Ω → Ω} (hd : IsDerivOn E d) (hdC : ∀ c ∈ C, d c ∈ C) {μ : Ω} (hμ : μ ∈ C)
    (hdw : d w = μ * w) : ∀ f ∈ E, f ≠ 0 → OrdGe ord (d f) (ord f) := by
  intro f hf hf0
  set B := IntermediateField.adjoin ℝ (insert w (C : Set Ω)) with hBdef
  have hBE : B ≤ E := IntermediateField.adjoin_le_iff.mpr (Set.insert_subset hwE hCE)
  have hdB : ∀ c ∈ B, d c ∈ B := by
    intro c hc
    refine hd.mem_of_mem_adjoin hBE le_rfl (fun x hx => ?_) hc
    rcases hx with rfl | hx
    · rw [hdw]
      exact mul_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hμ))
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _))
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (hdC x hx))
  have heq : IntermediateField.adjoin ℝ ({f} ∪ (B : Set Ω)) =
      IntermediateField.adjoin ℝ (insert f (insert w (C : Set Ω))) := by
    rw [Set.singleton_union, hBdef, IntermediateField.adjoin_insert_adjoin]
  have hTE : IntermediateField.adjoin ℝ ({f} ∪ (B : Set Ω)) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (Set.union_subset (Set.singleton_subset_iff.mpr hf) hBE)
  have hM := derivOn_mem_adjoin_algebraic hd hBE hdB (T := {f}) (by simpa using hEalg f hf) hTE
  rw [heq] at hM hTE
  exact ordGe_derivOn_core (hEalg f hf) ho hC hw hw0 (isDerivOn_restrict hd hTE hM) hdC hμ hdw f
    (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) hf0

end Helpers

section Main

universe u

variable {K : Type u} [Field K] [Algebra ℝ K]

/-- The conclusion of `exists_puiseux_coef` (`MomentFieldDependenceSeries`), with
`IsSeriesCoef` written out field by field. -/
theorem puiseux_coef_unfolded [CharZero K] {I r z : K} (hI : I ^ 2 = -1)
    {F : IntermediateField ℝ K} (hfg : ∃ S : Set K, S.Finite ∧ F = IntermediateField.adjoin ℝ S)
    (hIF : I ∈ F) (hrF : r ∈ F) (hzF : z ∈ F) (hr : Transcendental ℝ r)
    (halg : ∀ f ∈ F, IsAlgebraic (IntermediateField.adjoin ℝ ({I, r, z} : Set K)) f)
    {ord : K → ℚ} (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I, r} : Set K), c ≠ 0 → ord c = 0)
    (hz0 : z ≠ 0) (hz : ord z = -1) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra ℝ κ) (δ : κ → κ) (coef : ℚ → F → κ)
      (dr dz : F → F),
      IsRealDeriv δ ∧
      ((∀ q f g, coef q (f + g) = coef q f + coef q g) ∧
        (∀ a b f g, OrdGe (fun f : F => ord f) f a → OrdGe (fun f : F => ord f) g b →
          coef (a + b) (f * g) = coef a f * coef b g) ∧
        (∀ f, f ≠ 0 → coef ((fun f : F => ord f) f) f ≠ 0) ∧
        (∀ q f, f ≠ 0 → q < (fun f : F => ord f) f → coef q f = 0) ∧
        (∀ c : ℝ, coef 0 (algebraMap ℝ F c) = algebraMap ℝ κ c)) ∧
      coef (-1) ⟨z, hzF⟩ = 1 ∧ δ (coef 0 ⟨r, hrF⟩) = 1 ∧
      (∀ q f, IsAlgebraic (IntermediateField.adjoin ℝ ({coef 0 ⟨I, hIF⟩, coef 0 ⟨r, hrF⟩} : Set κ))
        (coef q f)) ∧
      (∀ D : K → K, IsRealDeriv D → D I = 0 → ∀ f : F,
        D f = D r * (dr f : K) + D z * (dz f : K)) ∧
      (∀ q f, coef q (dr f) = δ (coef q f)) ∧
      (∀ f : F, f ≠ 0 → OrdGe ord (dz f : K) (ord f + 1)) := by
  classical
  obtain ⟨S, hS, rfl⟩ := hfg
  set F := IntermediateField.adjoin ℝ S with hFdef
  let φ : K →ₐ[ℝ] AlgebraicClosure K := IsScalarTower.toAlgHom ℝ K (AlgebraicClosure K)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  obtain ⟨ordΩ, hoΩ, hext⟩ := exists_isOrder_extend_general φ.toRingHom ho
  have hext' : ∀ x : K, x ≠ 0 → ordΩ (φ x) = ord x := hext
  have hφ0 : ∀ x : K, x ≠ 0 → φ x ≠ 0 := fun x hx h => hx (hφ (by rw [h, map_zero]))
  -- the coefficient field `C = k̄`
  set kΩ := IntermediateField.adjoin ℝ ({φ I, φ r} : Set (AlgebraicClosure K)) with hkΩdef
  have hkΩmap : (IntermediateField.adjoin ℝ ({I, r} : Set K)).map φ = kΩ := by
    rw [IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_singleton]
  have hkΩ : ∀ c ∈ kΩ, c ≠ 0 → ordΩ c = 0 := by
    intro c hc hc0
    rw [← hkΩmap] at hc
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).mp hc
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hc0 (map_zero φ)
    rw [hext' x hx0]
    exact hk x hx hx0
  set C := algClosure kΩ with hCdef
  have hC : ∀ c ∈ C, c ≠ 0 → ordΩ c = 0 := fun c hc hc0 =>
    hoΩ.ord_eq_zero_of_isAlgebraic_of_mem hkΩ hc0 (mem_algClosure.mp hc)
  have hIk : φ I ∈ kΩ := IntermediateField.subset_adjoin _ _ (by simp)
  have hrk : φ r ∈ kΩ := IntermediateField.subset_adjoin _ _ (by simp)
  have hIC : φ I ∈ C := le_algClosure kΩ hIk
  have hrC : φ r ∈ C := le_algClosure kΩ hrk
  -- the root `t`
  have hφz0 : φ z ≠ 0 := hφ0 z hz0
  have hzΩ : ordΩ (φ z) = -1 := by rw [hext' z hz0, hz]
  set T := φ '' S with hTdef
  have hLmap : (IntermediateField.adjoin ℝ ({I, r, z} : Set K)).map φ =
      IntermediateField.adjoin ℝ (insert (φ z) (kΩ : Set (AlgebraicClosure K))) := by
    rw [IntermediateField.adjoin_map, hkΩdef, IntermediateField.adjoin_insert_adjoin]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx | hx | hx, rfl⟩
      · exact Or.inr (Or.inl (by rw [hx]))
      · exact Or.inr (Or.inr (by rw [hx]))
      · exact Or.inl (by rw [hx])
    · rintro (h | h | h)
      · exact ⟨z, Or.inr (Or.inr rfl), h.symm⟩
      · exact ⟨I, Or.inl rfl, h.symm⟩
      · exact ⟨r, Or.inr (Or.inl rfl), h.symm⟩
  have hFalg : ∀ x ∈ F, IsAlgebraic
      (IntermediateField.adjoin ℝ (insert (φ z) (kΩ : Set (AlgebraicClosure K)))) (φ x) := by
    intro x hx
    rw [← hLmap]
    exact isAlgebraic_map (halg x hx)
  have hTalg : ∀ s ∈ T, IsAlgebraic
      (IntermediateField.adjoin ℝ (insert (φ z) (kΩ : Set (AlgebraicClosure K)))) s := by
    rintro _ ⟨x, hx, rfl⟩
    exact hFalg x (IntermediateField.subset_adjoin _ _ hx)
  obtain ⟨e, t, he, htz, hV⟩ := exists_unramified_root (hS.image φ) hTalg hoΩ hkΩ hzΩ hφz0
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow he.ne', zero_mul] at htz
    exact zero_ne_one htz
  have heQ : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hto : ordΩ t = 1 / e := by
    have h1 := hoΩ.mul _ _ (pow_ne_zero e ht0) hφz0
    rw [htz, hoΩ.one, hoΩ.pow ht0, hzΩ] at h1
    field_simp
    linarith
  have hzt : φ z = (t⁻¹) ^ e := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_right htz
  set E := IntermediateField.adjoin ℝ (T ∪ insert t (C : Set (AlgebraicClosure K))) with hEdef
  have hCE : C ≤ E := fun c hc =>
    IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_insert_of_mem _ hc))
  have htE : t ∈ E := IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_insert _ _))
  have htiE : t⁻¹ ∈ E := inv_mem htE
  have hFE : ∀ x ∈ F, φ x ∈ E := by
    intro x hx
    have hle : F.map φ ≤ E := by
      rw [hFdef, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      intro y hy
      exact IntermediateField.subset_adjoin _ _ (Or.inl hy)
    exact hle ((IntermediateField.mem_map F).mpr ⟨x, hx, rfl⟩)
  -- `E` is algebraic over `kΩ(t⁻¹)`
  set B := IntermediateField.adjoin ℝ (insert t⁻¹ (kΩ : Set (AlgebraicClosure K))) with hBdef
  have htiB : t⁻¹ ∈ B := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hkB : kΩ ≤ B := fun c hc => IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hc)
  have hzB : IntermediateField.adjoin ℝ (insert (φ z) (kΩ : Set (AlgebraicClosure K))) ≤ B := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (rfl | hy)
    · rw [hzt]
      exact pow_mem htiB e
    · exact hkB hy
  have hEalgB : ∀ g ∈ E, IsAlgebraic B g := by
    have hle : E ≤ algClosure B := by
      rw [hEdef, IntermediateField.adjoin_le_iff]
      rintro y (⟨x, hx, rfl⟩ | rfl | hy)
      · exact mem_algClosure.mpr (isAlgebraic_of_le hzB (hTalg _ ⟨x, hx, rfl⟩))
      · refine mem_algClosure.mpr (isAlgebraic_of_mem ?_)
        rw [← inv_inv y]
        exact inv_mem htiB
      · exact mem_algClosure.mpr (isAlgebraic_of_le hkB (mem_algClosure.mp hy))
    exact fun g hg => mem_algClosure.mp (hle hg)
  -- the scaled order with `ord' t⁻¹ = -1`
  have heQ' : (0 : ℚ) < e := by exact_mod_cast he
  have ho' := isOrder_scale hoΩ heQ'
  have hti : (fun x => (e : ℚ) * ordΩ x) t⁻¹ = -1 := by
    show (e : ℚ) * ordΩ t⁻¹ = -1
    rw [hoΩ.inv ht0, hto]
    field_simp
  have hkΩ' : ∀ c ∈ kΩ, c ≠ 0 → (fun x => (e : ℚ) * ordΩ x) c = 0 := fun c hc hc0 => by
    simp only
    rw [hkΩ c hc hc0, mul_zero]
  have hC' : ∀ c ∈ C, c ≠ 0 → (fun x => (e : ℚ) * ordΩ x) c = 0 := fun c hc hc0 => by
    simp only
    rw [hC c hc hc0, mul_zero]
  -- residues
  have hres : ∀ g ∈ E, OrdGe ordΩ g 0 → ∃ c ∈ C, OrdGe ordΩ (g - c) (1 / e) := by
    intro g hg hg0
    have hgo : OrdGe (fun x => (e : ℚ) * ordΩ x) g 0 := by
      rcases hg0 with h | h
      · exact Or.inl h
      · exact Or.inr (by simp only; positivity)
    obtain ⟨c, hc, hgc⟩ := exists_residue_core (hEalgB g hg) ho' hkΩ' hti (inv_ne_zero ht0) g
      (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) hgo
    refine ⟨c, hc, ?_⟩
    rcases hgc with h | h
    · exact Or.inl h
    by_cases h0 : g - c = 0
    · exact Or.inl h0
    obtain ⟨j, hj⟩ := hV (g - c) (sub_mem hg (hCE hc)) h0
    have h' : (0 : ℚ) < (e : ℚ) * ordΩ (g - c) := h
    rw [hj] at h'
    have hj0 : (0 : ℚ) < j := by
      rwa [mul_div_cancel₀ _ heQ] at h'
    have hj1 : (1 : ℚ) ≤ j := by exact_mod_cast (show (1 : ℤ) ≤ j by exact_mod_cast hj0)
    refine Or.inr ?_
    rw [hj]
    exact div_le_div_of_nonneg_right hj1 heQ'.le
  -- the derivations: `t` is transcendental over `C`
  have htC : Transcendental C t := by
    intro halg'
    have := hoΩ.ord_eq_zero_of_isAlgebraic_of_mem hC ht0 halg'
    rw [hto] at this
    exact one_div_ne_zero heQ this
  set Ct := IntermediateField.adjoin ℝ (insert t (C : Set (AlgebraicClosure K))) with hCtdef
  have hCCt : C ≤ Ct := fun c hc => IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hc)
  have htCt : t ∈ Ct := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hzCt : IntermediateField.adjoin ℝ (insert (φ z) (kΩ : Set (AlgebraicClosure K))) ≤ Ct := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (rfl | hy)
    · rw [hzt]
      exact pow_mem (inv_mem htCt) e
    · exact hCCt (le_algClosure kΩ hy)
  have hTalgCt : ∀ s ∈ (hS.image φ).toFinset, IsAlgebraic Ct s := fun s hs =>
    isAlgebraic_of_le hzCt (hTalg s ((hS.image φ).mem_toFinset.mp hs))
  have hEeq : IntermediateField.adjoin ℝ ((((hS.image φ).toFinset : Finset _) : Set _) ∪
      (Ct : Set (AlgebraicClosure K))) = E := by
    rw [Set.Finite.coe_toFinset, hCtdef, adjoin_union_adjoin]
  have hEalgC : ∀ g ∈ E, IsAlgebraic
      (IntermediateField.adjoin ℝ (insert t⁻¹ (C : Set (AlgebraicClosure K)))) g := by
    have hBC : B ≤ IntermediateField.adjoin ℝ (insert t⁻¹ (C : Set (AlgebraicClosure K))) :=
      IntermediateField.adjoin.mono _ _ _
        (Set.insert_subset_insert (fun c hc => le_algClosure kΩ hc))
    exact fun g hg => isAlgebraic_of_le hBC (hEalgB g hg)
  have hdown : ∀ {d : AlgebraicClosure K → AlgebraicClosure K},
      (∀ f ∈ E, f ≠ 0 → OrdGe (fun x => (e : ℚ) * ordΩ x) (d f) ((e : ℚ) * ordΩ f)) →
      ∀ f ∈ E, f ≠ 0 → OrdGe ordΩ (d f) (ordΩ f) := by
    intro d h f hf hf0
    rcases h f hf hf0 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (le_of_mul_le_mul_left h1 heQ')
  -- `D_r`: `i ↦ 0`, `r ↦ 1` on `kΩ`, extended to `C`, then `t ↦ 0`, then to `E`
  set k₀ := IntermediateField.adjoin ℝ ({φ I} : Set (AlgebraicClosure K)) with hk₀def
  have hφI : (φ I) ^ 2 = -1 := by rw [← map_pow, hI, map_neg, map_one]
  have hrt : Transcendental k₀ (φ r) := by
    have hind : AlgebraicIndependent ℝ ![φ r] :=
      algebraicIndependent_iff_transcendental.mpr fun h => hr ((isAlgebraic_algHom_iff φ hφ).mp h)
    have := transcendental_adjoin_insert_I hφI hind (S := ∅) (i := 0) (by simp)
    have e0 : insert (φ I) (![φ r] '' (∅ : Set (Fin 1))) = ({φ I} : Set (AlgebraicClosure K)) := by
      simp
    rw [e0] at this
    exact this
  obtain ⟨d₁, hd₁, hd₁k, hd₁r⟩ :=
    exists_derivOn_adjoin_transcendental (isDerivOn_zero k₀) hrt (u := 1) (one_mem _)
  have hk₀eq : IntermediateField.adjoin ℝ (insert (φ r) (k₀ : Set (AlgebraicClosure K))) = kΩ := by
    rw [hk₀def, IntermediateField.adjoin_insert_adjoin, Set.pair_comm]
  rw [hk₀eq] at hd₁
  obtain ⟨d₂, hd₂, hd₂k⟩ := exists_derivOn_algClosure hd₁
  obtain ⟨d₃, hd₃, hd₃C, hd₃t⟩ :=
    exists_derivOn_adjoin_transcendental hd₂ htC (u := 0) (zero_mem _)
  obtain ⟨Dr, hDr, hDrCt⟩ := exists_derivOn_finset le_rfl hd₃ (hS.image φ).toFinset hTalgCt
  rw [hEeq] at hDr
  have hDrC' : ∀ c ∈ C, Dr c = d₂ c := fun c hc => by rw [hDrCt c (hCCt hc), hd₃C c hc]
  have hDrk : ∀ c ∈ kΩ, Dr c = d₁ c := fun c hc => by
    rw [hDrC' c (le_algClosure kΩ hc), hd₂k c hc]
  have hDrC : ∀ c ∈ C, Dr c ∈ C := fun c hc => by rw [hDrC' c hc]; exact hd₂.mem c hc
  have hDrt : Dr t = 0 := by rw [hDrCt t htCt, hd₃t]
  have hDrI : Dr (φ I) = 0 := by
    rw [hDrk _ hIk, hd₁k _ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))]
  have hDrr : Dr (φ r) = 1 := by rw [hDrk _ hrk, hd₁r]
  have hDro : ∀ f ∈ E, f ≠ 0 → OrdGe ordΩ (Dr f) (ordΩ f) := by
    refine hdown (ordGe_deriv_of_core ho' hC' hti (inv_ne_zero ht0) hCE htiE hEalgC hDr hDrC
      (zero_mem C) ?_)
    rw [hDr.inv htE ht0, hDrt]
    ring
  -- `θ = z ∂_z`: `C ↦ 0`, `t ↦ -t/e`, extended to `E`
  have hu : -(1 / (e : AlgebraicClosure K)) * t ∈ Ct :=
    mul_mem (neg_mem (div_mem (one_mem _) (natCast_mem _ e))) htCt
  obtain ⟨θ₁, hθ₁, hθ₁C, hθ₁t⟩ := exists_derivOn_adjoin_transcendental (isDerivOn_zero C) htC hu
  obtain ⟨θ, hθ, hθCt⟩ := exists_derivOn_finset le_rfl hθ₁ (hS.image φ).toFinset hTalgCt
  rw [hEeq] at hθ
  have hθC : ∀ c ∈ C, θ c = 0 := fun c hc => by rw [hθCt c (hCCt hc), hθ₁C c hc]
  have hθt : θ t = -(1 / (e : AlgebraicClosure K)) * t := by rw [hθCt t htCt, hθ₁t]
  have heΩ : (e : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hθti : θ t⁻¹ = (1 / (e : AlgebraicClosure K)) * t⁻¹ := by
    rw [hθ.inv htE ht0, hθt]
    field_simp
  have hθz : θ (φ z) = φ z := by
    rw [hzt]
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    push_cast at heΩ hθti ⊢
    have h1 : ((e' : AlgebraicClosure K) + 1) * (1 / ((e' : AlgebraicClosure K) + 1)) = 1 := by
      field_simp
    rw [hθ.pow htiE e', hθti, pow_succ]
    linear_combination (t⁻¹ ^ e' * t⁻¹) * h1
  have hθo : ∀ f ∈ E, f ≠ 0 → OrdGe ordΩ (θ f) (ordΩ f) :=
    hdown (ordGe_deriv_of_core ho' hC' hti (inv_ne_zero ht0) hCE htiE hEalgC hθ
      (fun c hc => by rw [hθC c hc]; exact zero_mem C)
      (div_mem (one_mem _) (natCast_mem _ e)) hθti)
  exact puiseux_coef_of_data hIF hrF hzF halg hz0 hz φ hoΩ hext' (C := C) (E := E)
    (small_algClosure (Set.toFinite _)) hCE hC hIC hrC (fun c hc => mem_algClosure.mp hc) he htz
    htE hFE hres hDr hDrC hDrt hDrI hDrr hDro hθ (hθC _ hIC) (hθC _ hrC) hθz hθo

end Main

end QS.MomentField.CoefSeries
