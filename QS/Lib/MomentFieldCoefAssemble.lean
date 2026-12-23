module

public import QS.Lib.MomentFieldOrder
public import QS.Lib.MomentFieldDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Algebra.Shrink
import QS.Lib.MomentFieldCoefSeries
import QS.Lib.MomentFieldPuiseuxCoords
import QS.Lib.MomentFieldPuiseuxCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Puiseux coefficients from data in an extension field

For `exists_puiseux_coef` (`MomentFieldDependenceSeries`). `puiseux_coef_of_data` derives its
conclusion (with `IsSeriesCoef` written out field by field, to avoid an import cycle) from
data in an extension `φ : K → Ω`:

* an order `ordΩ` of `Ω` extending `ord`; a coefficient field `C` (`ordΩ` trivial on it,
  containing `i, r`, algebraic over `ℝ(i, r)`, small); a field `E ⊇ C ∪ φ F ∪ {t}`;
* `t` with `t^e z = 1` and residues in `C` up to order `1/e` on `E` (`hres`): `t` is a
  uniformizer of `E` and `E ⊆ C((t))` in the sense of `MomentFieldCoefSeries`;
* derivations `D_r` (`D_r C ⊆ C`, `D_r t = 0`, `D_r i = 0`, `D_r r = 1`) and `θ`
  (`θ i = θ r = 0`, `θ z = z`) of `E` that do not lower orders.

Then `κ = Shrink C`, `coef q f` is the coefficient of `t^{e q} = z^{-q}` of `φ f`
(`CoefSeries.coefQ`), `δ = D_r` on `C`, `∂_r = D_r` and `∂_z = θ / z` pulled back to `F`; the
chain rule is the uniqueness of derivations on the separable extension `F / ℝ(i, r, z)`
(`IsDerivInto`).
-/

@[expose] public section

namespace QS.MomentField.CoefSeries

open Polynomial

section Transfer

variable {A B : Type*} [Field A] [Field B] [Algebra ℝ A] [Algebra ℝ B]

theorem aeval_map_equivMap (f : A →ₐ[ℝ] B) (L : IntermediateField ℝ A) (x : A) (p : L[X]) :
    aeval (f x) (p.map (L.equivMap f).toAlgHom.toRingHom) = f (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq, map_add]
  | monomial n c =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, map_mul, map_pow,
      IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply]
    rfl

/-- Algebraicity is carried along an embedding. -/
theorem isAlgebraic_map {f : A →ₐ[ℝ] B} {L : IntermediateField ℝ A} {x : A}
    (hx : IsAlgebraic L x) : IsAlgebraic (L.map f) (f x) := by
  obtain ⟨p, hp0, hpx⟩ := hx
  refine ⟨p.map (L.equivMap f).toAlgHom.toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (L.equivMap f).injective).mpr hp0
  · rw [aeval_map_equivMap, hpx, map_zero]

/-- Algebraicity is reflected by an embedding. -/
theorem isAlgebraic_of_map {f : A →ₐ[ℝ] B} (hf : Function.Injective f)
    {L : IntermediateField ℝ A} {x : A} (hx : IsAlgebraic (L.map f) (f x)) : IsAlgebraic L x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  refine ⟨p.map (L.equivMap f).symm.toAlgHom.toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (L.equivMap f).symm.injective).mpr hp0
  · apply hf
    have e : (p.map (L.equivMap f).symm.toAlgHom.toRingHom).map
        (L.equivMap f).toAlgHom.toRingHom = p := by
      ext n
      simp [Polynomial.coeff_map]
    rw [map_zero, ← aeval_map_equivMap, e, hpx]

end Transfer

section Pullback

variable {K Ω : Type*} [Field K] [Algebra ℝ K] [Field Ω] [Algebra ℝ Ω]

/-- A map of `F` read off from a map of `Ω` that preserves `φ F`. -/
theorem exists_pullback (φ : K →ₐ[ℝ] Ω) {F : IntermediateField ℝ K} {Δ : Ω → Ω}
    (hΔ : ∀ f ∈ F, Δ (φ f) ∈ F.map φ) : ∃ d : F → F, ∀ f : F, φ (d f) = Δ (φ f) := by
  choose g hgF hg using fun f : F => (IntermediateField.mem_map F).mp (hΔ f f.2)
  exact ⟨fun f => ⟨g f, hgF f⟩, hg⟩

open Classical in
/-- The pulled-back map, extended by `0`, is a derivation of `F`. -/
theorem isDerivOn_pullback (φ : K →ₐ[ℝ] Ω) (hφ : Function.Injective φ)
    {F : IntermediateField ℝ K} {E : IntermediateField ℝ Ω} (hFE : ∀ f ∈ F, φ f ∈ E)
    {Δ : Ω → Ω} (hΔ : IsDerivOn E Δ) {d : F → F} (hd : ∀ f : F, φ (d f) = Δ (φ f)) :
    IsDerivOn F (fun x => if hx : x ∈ F then (d ⟨x, hx⟩ : K) else 0) := by
  refine ⟨fun a ha => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_, fun c => ?_⟩
  · simp only [ha, ↓reduceDIte]
    exact (d ⟨a, ha⟩).2
  · simp only [ha, hb, add_mem ha hb, ↓reduceDIte]
    apply hφ
    rw [map_add, hd, hd, hd]
    show Δ (φ (a + b)) = Δ (φ a) + Δ (φ b)
    rw [map_add]
    exact hΔ.add _ (hFE a ha) _ (hFE b hb)
  · simp only [ha, hb, mul_mem ha hb, ↓reduceDIte]
    apply hφ
    rw [map_add, map_mul, map_mul, hd, hd, hd]
    show Δ (φ (a * b)) = Δ (φ a) * φ b + φ a * Δ (φ b)
    rw [map_mul]
    exact hΔ.mul _ (hFE a ha) _ (hFE b hb)
  · simp only [IntermediateField.algebraMap_mem F c, ↓reduceDIte]
    apply hφ
    rw [map_zero, hd]
    show Δ (φ (algebraMap ℝ K c)) = 0
    rw [AlgHom.commutes]
    exact hΔ.const c

/-- `OrdGe` is read through an embedding with compatible orders. -/
theorem ordGe_map (φ : K →ₐ[ℝ] Ω) (hφ : Function.Injective φ) {ord : K → ℚ} {ordΩ : Ω → ℚ}
    (hext : ∀ x : K, x ≠ 0 → ordΩ (φ x) = ord x) {x : K} {q : ℚ} :
    OrdGe ordΩ (φ x) q ↔ OrdGe ord x q := by
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero]
    exact ⟨fun _ => OrdGe.zero q, fun _ => OrdGe.zero q⟩
  have hφx : φ x ≠ 0 := fun h => hx (hφ (by rw [h, map_zero]))
  constructor
  · intro h
    exact Or.inr (by rw [← hext x hx]; exact h.resolve_left hφx)
  · intro h
    exact Or.inr (by rw [hext x hx]; exact h.resolve_left hx)

end Pullback

section Assemble

universe u v

variable {K : Type u} [Field K] [Algebra ℝ K]

open Classical in
/-- **Puiseux coefficients from data in an extension field.** See the module docstring. -/
theorem puiseux_coef_of_data [CharZero K] {I r z : K} {F : IntermediateField ℝ K}
    (hIF : I ∈ F) (hrF : r ∈ F) (hzF : z ∈ F)
    (halg : ∀ f ∈ F, IsAlgebraic (IntermediateField.adjoin ℝ ({I, r, z} : Set K)) f)
    {ord : K → ℚ} (hz0 : z ≠ 0) (hz : ord z = -1)
    {Ω : Type v} [Field Ω] [Algebra ℝ Ω] [CharZero Ω] (φ : K →ₐ[ℝ] Ω) {ordΩ : Ω → ℚ} (hoΩ : IsOrder ordΩ)
    (hext : ∀ x : K, x ≠ 0 → ordΩ (φ x) = ord x)
    {C E : IntermediateField ℝ Ω} (hsmall : Small.{0} C) (hCE : C ≤ E)
    (hC : ∀ c ∈ C, c ≠ 0 → ordΩ c = 0) (hIC : φ I ∈ C) (hrC : φ r ∈ C)
    (hCalg : ∀ c ∈ C, IsAlgebraic (IntermediateField.adjoin ℝ ({φ I, φ r} : Set Ω)) c)
    {e : ℕ} (he : 0 < e) {t : Ω} (htz : t ^ e * φ z = 1) (htE : t ∈ E)
    (hFE : ∀ f ∈ F, φ f ∈ E)
    (hres : ∀ g ∈ E, OrdGe ordΩ g 0 → ∃ c ∈ C, OrdGe ordΩ (g - c) (1 / e))
    {Dr θ : Ω → Ω} (hDr : IsDerivOn E Dr) (hDrC : ∀ c ∈ C, Dr c ∈ C) (hDrt : Dr t = 0)
    (hDrI : Dr (φ I) = 0) (hDrr : Dr (φ r) = 1)
    (hDro : ∀ f ∈ E, f ≠ 0 → OrdGe ordΩ (Dr f) (ordΩ f))
    (hθ : IsDerivOn E θ) (hθI : θ (φ I) = 0) (hθr : θ (φ r) = 0) (hθz : θ (φ z) = φ z)
    (hθo : ∀ f ∈ E, f ≠ 0 → OrdGe ordΩ (θ f) (ordΩ f)) :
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
  have hφ : Function.Injective φ := φ.toRingHom.injective
  -- the uniformizer
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow he.ne', zero_mul] at htz
    exact zero_ne_one htz
  have hφz0 : φ z ≠ 0 := fun h => hz0 (hφ (by rw [h, map_zero]))
  have hzt : φ z = t ^ (-(e : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_right htz
  have hto : ordΩ t = 1 / e := by
    have h1 := hoΩ.mul _ _ (pow_ne_zero e ht0) hφz0
    rw [htz, hoΩ.one, hoΩ.pow ht0, hext z hz0, hz] at h1
    have : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    field_simp
    linarith
  have hσ := sigma_pos he
  have hzE : φ z ∈ E := hFE z hzF
  -- derivations of `Ω` kill `t ^ j` when they kill `t`
  have hDrz : Dr (φ z) = 0 := by
    rw [hzt, zpow_neg, zpow_natCast, hDr.inv (pow_mem htE e) (pow_ne_zero e ht0)]
    rcases e with _ | e
    · exact absurd he (lt_irrefl 0)
    · rw [hDr.pow htE e, hDrt]
      ring
  have hDo : ∀ f ∈ E, ∀ q : ℚ, OrdGe ordΩ f q → OrdGe ordΩ (Dr f) q := by
    intro f hf q hfq
    by_cases hf0 : f = 0
    · rw [hf0, hDr.zero]
      exact OrdGe.zero q
    · exact (hDro f hf hf0).mono (hfq.resolve_left hf0)
  -- `D_r` and `θ` preserve `φ F`
  set L := IntermediateField.adjoin ℝ ({I, r, z} : Set K) with hLdef
  set FΩ := F.map φ with hFΩ
  set LΩ := IntermediateField.adjoin ℝ ({φ I, φ r, φ z} : Set Ω) with hLΩ
  have hLmap : L.map φ = LΩ := by
    rw [hLdef, IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton]
  have hLF : L ≤ F := IntermediateField.adjoin_le_iff.mpr (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hIF
    · exact hrF
    · exact hzF)
  have hLΩF : LΩ ≤ FΩ := by
    rw [← hLmap]
    exact IntermediateField.map_mono φ hLF
  have hFΩE : FΩ ≤ E := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map F).mp hy
    exact hFE x hx
  have hFΩalg : ∀ y ∈ (FΩ : Set Ω), IsAlgebraic LΩ y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map F).mp hy
    rw [← hLmap]
    exact isAlgebraic_map (halg x hx)
  have hFΩadj : IntermediateField.adjoin ℝ ((FΩ : Set Ω) ∪ LΩ) = FΩ := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) ?_
    · rintro y (hy | hy)
      · exact hy
      · exact hLΩF hy
    · intro y hy
      exact IntermediateField.subset_adjoin _ _ (Or.inl hy)
  have hpres : ∀ {d : Ω → Ω}, IsDerivOn E d → d (φ I) ∈ LΩ → d (φ r) ∈ LΩ → d (φ z) ∈ LΩ →
      ∀ y ∈ FΩ, d y ∈ FΩ := by
    intro d hd hdI hdr hdz y hy
    have hdL : ∀ c ∈ LΩ, d c ∈ LΩ := by
      intro c hc
      refine hd.mem_of_mem_adjoin (hLΩF.trans hFΩE) le_rfl (fun x hx => ?_) hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hdI
      · exact hdr
      · exact hdz
    have := Puiseux.derivOn_mem_adjoin_algebraic hd (hLΩF.trans hFΩE) hdL hFΩalg
      (by rw [hFΩadj]; exact hFΩE)
    rw [hFΩadj] at this
    exact this y hy
  have hzLΩ : φ z ∈ LΩ := IntermediateField.subset_adjoin _ _ (by simp)
  have hDrF := hpres hDr (by rw [hDrI]; exact zero_mem _) (by rw [hDrr]; exact one_mem _)
    (by rw [hDrz]; exact zero_mem _)
  have hθF := hpres hθ (by rw [hθI]; exact zero_mem _) (by rw [hθr]; exact zero_mem _)
    (by rw [hθz]; exact hzLΩ)
  have hφF : ∀ f ∈ F, φ f ∈ FΩ := fun f hf => (IntermediateField.mem_map F).mpr ⟨f, hf, rfl⟩
  -- `∂_z = θ / z`
  set Dz : Ω → Ω := fun y => θ y / φ z with hDzdef
  have hDz : IsDerivOn E Dz := by
    refine ⟨fun a ha => div_mem (hθ.mem a ha) hzE, fun a ha b hb => ?_, fun a ha b hb => ?_,
      fun c => ?_⟩
    · simp only [hDzdef, hθ.add a ha b hb, add_div]
    · simp only [hDzdef, hθ.mul a ha b hb]
      ring
    · simp only [hDzdef, hθ.const, zero_div]
  obtain ⟨dr, hdr⟩ := exists_pullback φ (F := F) (Δ := Dr) fun f hf => hDrF _ (hφF f hf)
  obtain ⟨dz, hdz⟩ := exists_pullback φ (F := F) (Δ := Dz) fun f hf =>
    div_mem (hθF _ (hφF f hf)) (hφF z hzF)
  -- the coefficient field `κ = Shrink C`
  let ι : C ≃ₐ[ℝ] Shrink.{0} C := (Shrink.algEquiv ℝ C).symm
  let ψ : Ω → Shrink.{0} C := fun y => if hy : y ∈ C then ι ⟨y, hy⟩ else 0
  have hψ : ∀ c (hc : c ∈ C), ψ c = ι ⟨c, hc⟩ := fun c hc => by simp only [ψ, hc, ↓reduceDIte]
  have hψadd : ∀ a ∈ C, ∀ b ∈ C, ψ (a + b) = ψ a + ψ b := by
    intro a ha b hb
    rw [hψ a ha, hψ b hb, hψ _ (add_mem ha hb), ← map_add]
    rfl
  have hψmul : ∀ a ∈ C, ∀ b ∈ C, ψ (a * b) = ψ a * ψ b := by
    intro a ha b hb
    rw [hψ a ha, hψ b hb, hψ _ (mul_mem ha hb), ← map_mul]
    rfl
  have hψ0 : ψ 0 = 0 := by
    rw [hψ 0 (zero_mem C)]
    exact map_zero ι
  have hψ1 : ψ 1 = 1 := by
    rw [hψ 1 (one_mem C)]
    exact map_one ι
  have hψinj : ∀ a ∈ C, ψ a = 0 → a = 0 := by
    intro a ha h
    rw [hψ a ha] at h
    have := ι.injective (h.trans (map_zero ι).symm)
    exact congrArg Subtype.val this
  have hψR : ∀ c : ℝ, ψ (algebraMap ℝ Ω c) = algebraMap ℝ (Shrink.{0} C) c := by
    intro c
    rw [hψ _ (IntermediateField.algebraMap_mem C c)]
    exact ι.commutes c
  have hψsymm : ∀ y : Shrink.{0} C, ψ (ι.symm y : Ω) = y := by
    intro y
    rw [hψ _ (ι.symm y).2]
    exact ι.apply_symm_apply y
  have hsymmψ : ∀ c (hc : c ∈ C), ((ι.symm (ψ c) : C) : Ω) = c := by
    intro c hc
    rw [hψ c hc, AlgEquiv.symm_apply_apply]
  let coef : ℚ → F → Shrink.{0} C := fun q f => ψ (coefQ ordΩ C t e (φ f) q)
  let δ : Shrink.{0} C → Shrink.{0} C := fun y => ψ (Dr (ι.symm y : Ω))
  have hδψ : ∀ c ∈ C, δ (ψ c) = ψ (Dr c) := by
    intro c hc
    simp only [δ]
    rw [hsymmψ c hc]
  have hcE : ∀ f : F, φ f ∈ E := fun f => hFE f f.2
  have hcC : ∀ (f : F) (q : ℚ), coefQ ordΩ C t e (φ f) q ∈ C := fun f q =>
    coefQ_mem hoΩ hC he ht0 hto hCE htE hres (hcE f) q
  have hφ0 : ∀ f : F, f ≠ 0 → φ f ≠ 0 := by
    intro f hf h
    exact hf (Subtype.ext (hφ (by rw [h]; exact (map_zero φ).symm)))
  have hsub : ∀ {f : F} {a : ℚ}, OrdGe (fun f : F => ord f) f a → OrdGe ordΩ (φ f) a := by
    intro f a h
    refine (ordGe_map φ hφ hext).mpr ?_
    rcases h with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr h
  refine ⟨Shrink.{0} C, inferInstance, inferInstance, δ, coef, dr, dz, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- `δ` is a derivation
  · have ha : ∀ y : Shrink.{0} C, (ι.symm y : Ω) ∈ E := fun y => hCE (ι.symm y).2
    have hD : ∀ y : Shrink.{0} C, Dr (ι.symm y : Ω) ∈ C := fun y => hDrC _ (ι.symm y).2
    refine ⟨fun a b => ?_, fun a b => ?_, fun c => ?_⟩
    · simp only [δ, map_add, IntermediateField.coe_add]
      rw [hDr.add _ (ha a) _ (ha b), hψadd _ (hD a) _ (hD b)]
    · simp only [δ, map_mul, IntermediateField.coe_mul]
      rw [hDr.mul _ (ha a) _ (ha b), hψadd _ (mul_mem (hD a) (ι.symm b).2) _
        (mul_mem (ι.symm a).2 (hD b)), hψmul _ (hD a) _ (ι.symm b).2,
        hψmul _ (ι.symm a).2 _ (hD b), hψsymm, hψsymm]
    · simp only [δ, AlgEquiv.commutes]
      show ψ (Dr (algebraMap ℝ Ω c)) = 0
      rw [hDr.const, hψ0]
  -- `IsSeriesCoef`
  · intro q f g
    simp only [coef, IntermediateField.coe_add, map_add]
    rw [coefQ_add hoΩ hC he ht0 hto hCE htE hres (hcE f) (hcE g), hψadd _ (hcC f q) _ (hcC g q)]
  · intro a b f g hfa hgb
    simp only [coef, IntermediateField.coe_mul, map_mul]
    rw [coefQ_mul hoΩ hC he ht0 hto hCE htE hres (hcE f) (hcE g) (hsub hfa) (hsub hgb),
      hψmul _ (hcC f a) _ (hcC g b)]
  · intro f hf
    simp only [coef]
    intro h
    have hf' : (f : K) ≠ 0 := fun h0 => hf (Subtype.ext h0)
    have := coefQ_ne_zero hoΩ hC he ht0 hto hCE htE hres (hcE f) (hφ0 f hf)
    rw [hext _ hf'] at this
    exact this (hψinj _ (hcC f _) h)
  · intro q f hf hq
    simp only [coef]
    have hf' : (f : K) ≠ 0 := fun h0 => hf (Subtype.ext h0)
    rw [coefQ_eq_zero_of_lt hoΩ hC he ht0 hto hCE htE hres (hcE f) (hφ0 f hf)
      (by rw [hext _ hf']; exact hq), hψ0]
  · intro c
    simp only [coef]
    show ψ (coefQ ordΩ C t e (φ (algebraMap ℝ K c)) 0) = _
    rw [AlgHom.commutes, coefQ_const hoΩ hC he ht0 hto hCE htE hres
      (IntermediateField.algebraMap_mem C c), hψR]
  -- normalization
  · simp only [coef]
    show ψ (coefQ ordΩ C t e (φ z) (-1)) = 1
    rw [hzt, coefQ_zpow hoΩ hC he ht0 hto hCE htE hres, hψ1]
  · simp only [coef]
    show δ (ψ (coefQ ordΩ C t e (φ r) 0)) = 1
    rw [coefQ_const hoΩ hC he ht0 hto hCE htE hres hrC, hδψ _ hrC, hDrr, hψ1]
  -- algebraicity
  · intro q f
    set c := coefQ ordΩ C t e (φ f) q
    have hc : c ∈ C := hcC f q
    let s : Set C := {⟨φ I, hIC⟩, ⟨φ r, hrC⟩}
    have hs1 : (IntermediateField.adjoin ℝ s).map C.val =
        IntermediateField.adjoin ℝ ({φ I, φ r} : Set Ω) := by
      rw [IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_singleton]
      rfl
    have h1 : IsAlgebraic (IntermediateField.adjoin ℝ s) (⟨c, hc⟩ : C) := by
      refine isAlgebraic_of_map (f := C.val) Subtype.val_injective ?_
      rw [hs1]
      exact hCalg c hc
    have h2 := isAlgebraic_map (f := ι.toAlgHom) h1
    have hs2 : (IntermediateField.adjoin ℝ s).map ι.toAlgHom =
        IntermediateField.adjoin ℝ ({coef 0 ⟨I, hIF⟩, coef 0 ⟨r, hrF⟩} : Set (Shrink.{0} C)) := by
      rw [IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_singleton]
      simp only [coef]
      show _ = IntermediateField.adjoin ℝ {ψ (coefQ ordΩ C t e (φ I) 0),
        ψ (coefQ ordΩ C t e (φ r) 0)}
      rw [coefQ_const hoΩ hC he ht0 hto hCE htE hres hIC,
        coefQ_const hoΩ hC he ht0 hto hCE htE hres hrC, hψ _ hIC, hψ _ hrC]
      rfl
    rw [hs2] at h2
    simp only [coef]
    rw [hψ c hc]
    exact h2
  -- the chain rule
  · intro D hD hDI f
    have hdr' := isDerivOn_pullback φ hφ hFE hDr hdr
    have hdz' := isDerivOn_pullback φ hφ hFE hDz hdz
    set dr' : K → K := fun x => if hx : x ∈ F then (dr ⟨x, hx⟩ : K) else 0 with hdr'def
    set dz' : K → K := fun x => if hx : x ∈ F then (dz ⟨x, hx⟩ : K) else 0 with hdz'def
    have hval : ∀ (d : F → F) (Δ : Ω → Ω), (∀ f : F, φ (d f) = Δ (φ f)) → ∀ x (hx : x ∈ F)
        (y : K), Δ (φ x) = φ y → (d ⟨x, hx⟩ : K) = y := by
      intro d Δ hd x hx y hy
      apply hφ
      rw [hd]
      exact hy
    have hrI : dr' I = 0 := by
      simp only [hdr'def, hIF, ↓reduceDIte]
      exact hval dr Dr hdr I hIF 0 (by rw [hDrI, map_zero])
    have hrr : dr' r = 1 := by
      simp only [hdr'def, hrF, ↓reduceDIte]
      exact hval dr Dr hdr r hrF 1 (by rw [hDrr, map_one])
    have hrz : dr' z = 0 := by
      simp only [hdr'def, hzF, ↓reduceDIte]
      exact hval dr Dr hdr z hzF 0 (by rw [hDrz, map_zero])
    have hzI : dz' I = 0 := by
      simp only [hdz'def, hIF, ↓reduceDIte]
      exact hval dz Dz hdz I hIF 0 (by simp only [hDzdef, hθI, zero_div, map_zero])
    have hzr : dz' r = 0 := by
      simp only [hdz'def, hrF, ↓reduceDIte]
      exact hval dz Dz hdz r hrF 0 (by simp only [hDzdef, hθr, zero_div, map_zero])
    have hzz : dz' z = 1 := by
      simp only [hdz'def, hzF, ↓reduceDIte]
      exact hval dz Dz hdz z hzF 1 (by simp only [hDzdef, hθz, div_self hφz0, map_one])
    set Δ : K → K := fun x => D x - (D r * dr' x + D z * dz' x) with hΔdef
    have hΔ : IsDerivInto F Δ := by
      refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_, fun c => ?_⟩
      · simp only [hΔdef, hD.add, hdr'.add a ha b hb, hdz'.add a ha b hb]
        ring
      · simp only [hΔdef, hD.mul, hdr'.mul a ha b hb, hdz'.mul a ha b hb]
        ring
      · simp only [hΔdef, hD.const, hdr'.const, hdz'.const]
        ring
    have hkillL : ∀ c ∈ L, Δ c = 0 := by
      intro c hc
      refine hΔ.eq_zero_of_mem_adjoin hLF (fun y hy => ?_) hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · simp only [hΔdef, hDI, hrI, hzI]
        ring
      · simp only [hΔdef, hrr, hzr]
        ring
      · simp only [hΔdef, hrz, hzz]
        ring
    have h0 : Δ f = 0 := hΔ.eq_zero_of_isAlgebraic hLF hkillL f.2 (halg f f.2)
    have e1 : dr' f = (dr f : K) := by simp only [hdr'def, f.2, ↓reduceDIte]
    have e2 : dz' f = (dz f : K) := by simp only [hdz'def, f.2, ↓reduceDIte]
    simp only [hΔdef] at h0
    rw [← e1, ← e2]
    linear_combination h0
  -- `∂_r` acts on every coefficient
  · intro q f
    simp only [coef]
    rw [hdr, coefQ_deriv hoΩ hC he ht0 hto hCE htE hres hDr hDrC hDrt hDo (hcE f),
      ← hδψ _ (hcC f q)]
  -- `∂_z` raises orders by one
  · intro f hf
    have hf' : (f : K) ≠ 0 := fun h0 => hf (Subtype.ext h0)
    refine (ordGe_map φ hφ hext).mp ?_
    rw [hdz]
    have h1 := hoΩ.ge_div (hθo _ (hcE f) (hφ0 f hf)) hφz0
    rw [hext _ hf', hext _ hz0, hz] at h1
    simp only [hDzdef]
    exact h1.mono (by linarith)

end Assemble

end QS.MomentField.CoefSeries
