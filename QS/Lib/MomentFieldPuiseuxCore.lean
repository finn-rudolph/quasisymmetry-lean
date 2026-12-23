module

public import QS.Lib.MomentFieldPuiseuxLocal
public import QS.Lib.MomentFieldPuiseuxCoords
public import QS.Lib.MomentFieldPuiseuxPlace
import QS.Lib.MomentFieldValuationBridge
import QS.Lib.MomentFieldValuationPole
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivations do not lower the order over `z = ∞`: the argument in an algebraically closed field

For `ordGe_derivOn_of_isAlgebraic` (`MomentFieldPuiseuxBound`). `K` is algebraically closed,
`ord` is trivial on `k`, `ord z = -1`, `h` is algebraic over `k(z)`, `F = k(z, h)`, `d` a
derivation of `F` with `d(k) ⊆ k`, `d z = μ z`, `μ ∈ k`. Write `k̄` for the elements algebraic
over `k` and `E₁ = k̄(z, h)`.

1. `E₁` is discretely valued: a uniformizer `π`, `ord π = 1/e` (`exists_uniformizer_core`), and
   its residue field is `k̄` (`exists_residue_core`, both in `MomentFieldPuiseuxPlace`); so every
   `g ∈ E₁` of order `≥ 0` is approximated by polynomials in `π` over `k̄` (`exists_approx`).
2. Every `g ∈ E₁` is a simple root of a polynomial with coefficients of order `≥ 0` in `k(π)`
   (`exists_relation_core`, `MomentFieldPuiseuxPlace`).
3. Only finitely many constants `T ⊆ k̄` enter: `d` extends to `E' = F(T)`
   (`exists_derivOn_finset`), keeps `k' = k(T)` (`derivOn_mem_adjoin_algebraic`), and the local
   calculus of `MomentFieldPuiseuxLocal` applies on `F₀ = k'(π)`.
4. **Bootstrap.** With `δ₀ = min(0, ord dπ)`, continuity gives `ord (dU) ≥ δ₀` for the unit
   `U = z⁻¹/πᵉ`; from `e dπ/π = -μ - dU/U` follows `ord dπ ≥ ord π`. Then continuity with `δ = 0`
   gives `ord (du) ≥ 0` for `u = f/πʲ`, hence `ord (df) ≥ ord f`.
-/

@[expose] public section

namespace QS.MomentField.Puiseux

open Finset Polynomial

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- `d` extends along finitely many elements algebraic over `k ≤ F`. -/
theorem exists_derivOn_finset [CharZero K] {k F : IntermediateField ℝ K} (hkF : k ≤ F)
    {d : K → K} (hd : IsDerivOn F d) (T : Finset K) (hT : ∀ c ∈ T, IsAlgebraic k c) :
    ∃ d' : K → K, IsDerivOn (IntermediateField.adjoin ℝ ((T : Set K) ∪ F)) d' ∧
      ∀ c ∈ F, d' c = d c := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨d, ?_, fun _ _ => rfl⟩
    simpa [IntermediateField.adjoin_self] using hd
  | insert c T hc ih =>
    obtain ⟨d₁, hd₁, h₁⟩ := ih fun x hx => hT x (mem_insert_of_mem hx)
    have hFle : F ≤ IntermediateField.adjoin ℝ ((T : Set K) ∪ F) := fun x hx =>
      IntermediateField.subset_adjoin _ _ (Or.inr hx)
    have halg : IsAlgebraic (IntermediateField.adjoin ℝ ((T : Set K) ∪ F)) c :=
      isAlgebraic_of_le (hkF.trans hFle) (hT c (mem_insert_self c T))
    obtain ⟨d₂, hd₂, h₂⟩ := exists_derivOn_adjoin_algebraic hd₁ halg
    rw [IntermediateField.adjoin_insert_adjoin] at hd₂
    have e : insert c ((T : Set K) ∪ F) = ((insert c T : Finset K) : Set K) ∪ F := by
      rw [Finset.coe_insert, Set.insert_union]
    rw [e] at hd₂
    exact ⟨d₂, hd₂, fun x hx => by rw [h₂ x (hFle hx), h₁ x hx]⟩

/-- A derivation of `E ⊇ k(T)` with `d(k) ⊆ k`, `T` algebraic over `k`, maps `k(T)` into itself. -/
theorem derivOn_mem_adjoin_algebraic [CharZero K] {k E : IntermediateField ℝ K} {d : K → K}
    (hd : IsDerivOn E d) (hkE : k ≤ E) (hdk : ∀ c ∈ k, d c ∈ k) {T : Set K}
    (hT : ∀ c ∈ T, IsAlgebraic k c) (hTE : IntermediateField.adjoin ℝ (T ∪ k) ≤ E) :
    ∀ c ∈ IntermediateField.adjoin ℝ (T ∪ k), d c ∈ IntermediateField.adjoin ℝ (T ∪ k) := by
  have hdk' : IsDerivOn k d := ⟨hdk, fun a ha b hb => hd.add a (hkE ha) b (hkE hb),
    fun a ha b hb => hd.mul a (hkE ha) b (hkE hb), hd.const⟩
  intro c hc
  refine hd.mem_of_mem_adjoin hTE le_rfl (fun x hx => ?_) hc
  rcases hx with hx | hx
  · have hxE : x ∈ E := hTE (IntermediateField.subset_adjoin _ _ (Or.inl hx))
    have hint := (hT x hx).isIntegral
    have hsep : (minpoly k x).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have hm' : aeval x (derivative (minpoly k x)) ≠ 0 :=
      hsep.aeval_derivative_ne_zero (minpoly.aeval k x)
    have e := derivOn_aeval hd hkE hxE (minpoly k x)
    rw [minpoly.aeval, hd.zero] at e
    have e' : d x = -coeffDeriv d x (minpoly k x) / aeval x (derivative (minpoly k x)) := by
      rw [eq_div_iff hm']
      linear_combination (-1 : K) * e
    have hle : IntermediateField.adjoin ℝ (insert x (k : Set K)) ≤
        IntermediateField.adjoin ℝ (T ∪ k) := by
      apply IntermediateField.adjoin.mono
      intro y hy
      rcases hy with rfl | hy
      · exact Or.inl hx
      · exact Or.inr hy
    rw [e']
    exact hle (div_mem (neg_mem (coeffDeriv_mem hdk' x _)) (aeval_mem_adjoin_insert x _))
  · exact IntermediateField.subset_adjoin _ _ (Or.inr (hdk x hx))

/-- Approximation by polynomials in a uniformizer with coefficients in a residue field. -/
theorem exists_approx {E₁ kb : IntermediateField ℝ K} (hkE : kb ≤ E₁) {ord : K → ℚ}
    (ho : IsOrder ord) {π : K} (hπE : π ∈ E₁) (hπ0 : π ≠ 0)
    (hdisc : ∀ g ∈ E₁, g ≠ 0 → 0 < ord g → ord π ≤ ord g)
    (hres : ∀ g ∈ E₁, OrdGe ord g 0 → ∃ c ∈ kb, g - c = 0 ∨ 0 < ord (g - c)) :
    ∀ N : ℕ, ∀ g ∈ E₁, OrdGe ord g 0 → ∃ p : kb[X], OrdGe ord (g - aeval π p) (N * ord π) := by
  intro N
  induction N with
  | zero =>
    intro g _ hg
    exact ⟨0, by simpa using hg⟩
  | succ N ih =>
    intro g hg hg0
    obtain ⟨c, hc, hgc⟩ := hres g hg hg0
    have hgcE : g - c ∈ E₁ := sub_mem hg (hkE hc)
    have hgc' : OrdGe ord (g - c) (ord π) := by
      rcases hgc with h0 | hpos
      · exact Or.inl h0
      · by_cases h0 : g - c = 0
        · exact Or.inl h0
        · exact Or.inr (hdisc _ hgcE h0 hpos)
    set g₁ := (g - c) / π with hg₁
    have hg₁E : g₁ ∈ E₁ := div_mem hgcE hπE
    have hg₁0 : OrdGe ord g₁ 0 := by
      have := ho.ge_div hgc' hπ0
      rwa [sub_self] at this
    obtain ⟨p₁, hp₁⟩ := ih g₁ hg₁E hg₁0
    refine ⟨C ⟨c, hc⟩ + X * p₁, ?_⟩
    have e : g - aeval π (C ⟨c, hc⟩ + X * p₁) = π * (g₁ - aeval π p₁) := by
      rw [map_add, map_mul, aeval_C, aeval_X, IntermediateField.algebraMap_apply, hg₁]
      field_simp
      ring
    rw [e]
    refine (ho.ge_mul (OrdGe.of_eq rfl) hp₁).mono ?_
    push_cast
    linarith

/-- The derivative of an integer power. -/
theorem derivOn_zpow {E : IntermediateField ℝ K} {d : K → K} (hd : IsDerivOn E d) {π : K}
    (hπE : π ∈ E) (hπ0 : π ≠ 0) (j : ℤ) : d (π ^ j) = j * π ^ j / π * d π := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast, derivOn_pow' hd hπE n]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
  · rw [zpow_neg, zpow_natCast, hd.inv (pow_mem hπE n) (pow_ne_zero _ hπ0),
      derivOn_pow' hd hπE n]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

/-- **The bound in an algebraically closed field.** See the module docstring. -/
theorem ordGe_derivOn_core [IsAlgClosed K] [CharZero K] {k : IntermediateField ℝ K} {z h : K}
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ (insert z (k : Set K))) h)
    {ord : K → ℚ} (ho : IsOrder ord) (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) (hz : ord z = -1)
    (hz0 : z ≠ 0) {d : K → K}
    (hd : IsDerivOn (IntermediateField.adjoin ℝ (insert h (insert z (k : Set K)))) d)
    (hdk : ∀ c ∈ k, d c ∈ k) {μ : K} (hμ : μ ∈ k) (hdz : d z = μ * z) :
    ∀ f ∈ IntermediateField.adjoin ℝ (insert h (insert z (k : Set K))), f ≠ 0 →
      OrdGe ord (d f) (ord f) := by
  classical
  intro f hf hf0
  set F := IntermediateField.adjoin ℝ (insert h (insert z (k : Set K))) with hFdef
  set kb := algClosure k with hkbdef
  set E₁ := IntermediateField.adjoin ℝ (insert h (insert z (kb : Set K))) with hE₁def
  have hkkb : k ≤ kb := le_algClosure k
  have hkF : k ≤ F := fun c hc =>
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc))
  have hFE₁ : F ≤ E₁ := IntermediateField.adjoin.mono _ _ _
    (Set.insert_subset_insert (Set.insert_subset_insert hkkb))
  have hkbE₁ : kb ≤ E₁ := fun c hc =>
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc))
  have hkb : ∀ c ∈ kb, c ≠ 0 → ord c = 0 := fun c hc hc0 =>
    ho.ord_eq_zero_of_isAlgebraic_of_mem hk hc0 (mem_algClosure.mp hc)
  have hzF : z ∈ F :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  -- step 1: uniformizer, residues, approximations
  obtain ⟨π, hπE₁, hπ0, e, he, hπo, hdisc⟩ := exists_uniformizer_core halg ho hk hz hz0
  have he' : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hσ : 0 < ord π := by rw [hπo]; positivity
  have hdisc' : ∀ g ∈ E₁, g ≠ 0 → 0 < ord g → ord π ≤ ord g := by
    intro g hg hg0 hpos
    obtain ⟨j, hj⟩ := hdisc g hg hg0
    rw [hj] at hpos ⊢
    have hj1 : (0 : ℚ) < j := by
      by_contra hc
      have hc' : (j : ℚ) ≤ 0 := not_lt.mp hc
      nlinarith
    have hj2 : (1 : ℤ) ≤ j := by exact_mod_cast hj1
    have hj3 : (1 : ℚ) ≤ j := by exact_mod_cast hj2
    nlinarith
  have hres := exists_residue_core halg ho hk hz hz0
  have happrox : ∀ Q : ℚ, ∀ g ∈ E₁, OrdGe ord g 0 →
      ∃ p : kb[X], OrdGe ord (g - aeval π p) Q := by
    intro Q g hg hg0
    obtain ⟨p, hp⟩ := exists_approx hkbE₁ ho hπE₁ hπ0 hdisc' hres ⌈Q / ord π⌉₊ g hg hg0
    refine ⟨p, hp.mono ?_⟩
    have h1 : Q / ord π ≤ ⌈Q / ord π⌉₊ := Nat.le_ceil _
    exact (div_le_iff₀ hσ).mp h1
  -- the units `u = f / πʲ` and `U = z⁻¹ / πᵉ`
  obtain ⟨j, hj⟩ := hdisc f (hFE₁ hf) hf0
  have hπj : π ^ j ≠ 0 := zpow_ne_zero j hπ0
  set u := f / π ^ j with hu
  have huE₁ : u ∈ E₁ := div_mem (hFE₁ hf) (zpow_mem hπE₁ j)
  have hu0 : u ≠ 0 := div_ne_zero hf0 hπj
  have huo : ord u = 0 := by
    rw [hu, ho.div hf0 hπj, ord_zpow ho hπ0, hj]
    ring
  obtain ⟨e₁, rfl⟩ : ∃ e₁, e = e₁ + 1 := ⟨e - 1, by omega⟩
  have hπe : π ^ (e₁ + 1) ≠ 0 := pow_ne_zero _ hπ0
  have hzi : z⁻¹ ∈ F := inv_mem hzF
  set U := z⁻¹ / π ^ (e₁ + 1) with hU
  have hUE₁ : U ∈ E₁ := div_mem (hFE₁ hzi) (pow_mem hπE₁ _)
  have hU0 : U ≠ 0 := div_ne_zero (inv_ne_zero hz0) hπe
  have hUo : ord U = 0 := by
    rw [hU, ho.div (inv_ne_zero hz0) hπe, ho.inv hz0, ho.pow hπ0, hz, hπo]
    field_simp
    ring
  -- step 2: relations
  obtain ⟨nu, au, hauF, hau0, hPu, hPu'⟩ :=
    exists_relation_core halg ho hk hπE₁ hπ0 hσ u huE₁
  obtain ⟨nU, aU, haUF, haU0, hPU, hPU'⟩ :=
    exists_relation_core halg ho hk hπE₁ hπ0 hσ U hUE₁
  obtain ⟨pu, hpu⟩ := happrox (ord (∑ i ∈ range nu, (i : K) * au i * u ^ (i - 1)) + ord π) u
    huE₁ (Or.inr huo.ge)
  obtain ⟨pU, hpU⟩ := happrox (ord (∑ i ∈ range nU, (i : K) * aU i * U ^ (i - 1)) + ord π) U
    hUE₁ (Or.inr hUo.ge)
  -- step 3: finitely many constants
  obtain ⟨T₀, hT₀S, hπT₀⟩ := IntermediateField.exists_finset_of_mem_adjoin hπE₁
  set T : Finset K := T₀.filter (· ∈ kb) ∪ pu.support.image (fun i => (pu.coeff i : K)) ∪
    pU.support.image (fun i => (pU.coeff i : K)) with hTdef
  have hTkb : ∀ c ∈ T, c ∈ kb := by
    intro c hc
    simp only [hTdef, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hc
    rcases hc with (⟨_, hc⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
    · exact hc
    · exact (pu.coeff i).2
    · exact (pU.coeff i).2
  have hTalg : ∀ c ∈ T, IsAlgebraic k c := fun c hc => mem_algClosure.mp (hTkb c hc)
  obtain ⟨d', hd', hd'F⟩ := exists_derivOn_finset hkF hd T hTalg
  set E' := IntermediateField.adjoin ℝ ((T : Set K) ∪ F) with hE'def
  set k' := IntermediateField.adjoin ℝ ((T : Set K) ∪ k) with hk'def
  have hFE' : F ≤ E' := fun x hx => IntermediateField.subset_adjoin _ _ (Or.inr hx)
  have hk'E' : k' ≤ E' := IntermediateField.adjoin.mono _ _ _
    (Set.union_subset_union_right _ hkF)
  have hkk' : k ≤ k' := fun x hx => IntermediateField.subset_adjoin _ _ (Or.inr hx)
  have hπE' : π ∈ E' := by
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hπT₀
    intro x hx
    rcases hT₀S hx with rfl | rfl | hxkb
    · exact hFE' (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _))
    · exact hFE' hzF
    · refine IntermediateField.subset_adjoin _ _ (Or.inl ?_)
      have : x ∈ T := by
        simp only [hTdef, Finset.mem_union, Finset.mem_filter]
        exact Or.inl (Or.inl ⟨hx, hxkb⟩)
      exact this
  have hk'kb : k' ≤ kb := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | hx)
    · exact hTkb x hx
    · exact hkkb hx
  have hk' : ∀ c ∈ k', c ≠ 0 → ord c = 0 := fun c hc hc0 => hkb c (hk'kb hc) hc0
  have hdk' : ∀ c ∈ k', d' c ∈ k' :=
    derivOn_mem_adjoin_algebraic hd' (hkF.trans hFE')
      (fun c hc => by rw [hd'F c (hkF hc)]; exact hdk c hc) (fun c hc => hTalg c hc) hk'E'
  set F₀ := IntermediateField.adjoin ℝ (insert π (k' : Set K)) with hF₀def
  have hF₀E' : F₀ ≤ E' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | hx)
    · exact hπE'
    · exact hk'E' hx
  have hkF₀ : IntermediateField.adjoin ℝ (insert π (k : Set K)) ≤ F₀ :=
    IntermediateField.adjoin.mono _ _ _ (Set.insert_subset_insert hkk')
  have happF₀ : ∀ p : kb[X], (∀ i ∈ p.support, (p.coeff i : K) ∈ T) → aeval π p ∈ F₀ := by
    intro p hp
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    refine mul_mem ?_ (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) i)
    by_cases hi : i ∈ p.support
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _
        (IntermediateField.subset_adjoin _ _ (Or.inl (hp i hi))))
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact zero_mem F₀
  have hpuF₀ : aeval π pu ∈ F₀ := happF₀ pu fun i hi => by
    simp only [hTdef, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
  have hpUF₀ : aeval π pU ∈ F₀ := happF₀ pU fun i hi => by
    simp only [hTdef, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨i, hi, rfl⟩
  have hpu0 : OrdGe ord (aeval π pu) 0 := ge_aeval_pi ho hkb hσ pu
  have hpU0 : OrdGe ord (aeval π pU) 0 := ge_aeval_pi ho hkb hσ pU
  -- step 4: the bootstrap
  have base := fun (δ : ℚ) (hδ : δ ≤ 0) (hdπ : OrdGe ord (d' π) δ) =>
    ordGe_derivOn_base hd' hk'E' hdk' ho hk' hπE' hπ0 hσ hδ hdπ hF₀E'
  set δ₀ : ℚ := if d' π = 0 then 0 else min 0 (ord (d' π)) with hδ₀
  have hδ₀0 : δ₀ ≤ 0 := by
    rw [hδ₀]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hdπδ₀ : OrdGe ord (d' π) δ₀ := by
    by_cases h0 : d' π = 0
    · exact Or.inl h0
    · right
      simp only [hδ₀, h0, ite_false]
      exact min_le_right _ _
  have hUE' : U ∈ E' := div_mem (hFE' hzi) (pow_mem hπE' _)
  have hdU : OrdGe ord (d' U) δ₀ :=
    ordGe_derivOn_of_relation hF₀E' hd' ho hσ.le
      (fun a ha => (base δ₀ hδ₀0 hdπδ₀ a ha).1) (fun a ha => (base δ₀ hδ₀0 hdπδ₀ a ha).2)
      hUE' (Or.inr hUo.ge) (fun i => hkF₀ (haUF i)) haU0 hPU hPU' hpUF₀ hpU0 hpU le_rfl
  have hdzi : d' z⁻¹ = -μ * z⁻¹ := by
    rw [hd'.inv (hFE' hzF) hz0, hd'F z hzF, hdz]
    field_simp
  have key : d' π = -(π / ((e₁ + 1 : ℕ) : K)) * (μ + d' U / U) := by
    have hdU' : d' U = (d' z⁻¹ * π ^ (e₁ + 1) - z⁻¹ * d' (π ^ (e₁ + 1))) / (π ^ (e₁ + 1)) ^ 2 :=
      hd'.div (hFE' hzi) (pow_mem hπE' _) hπe
    rw [hdU', hdzi, hd'.pow hπE' e₁, hU]
    have hz' : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have hcast : ((e₁ + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero e₁)
    field_simp
    push_cast
    ring
  have hμ0 : OrdGe ord μ 0 := ge_of_mem hk hμ
  have hecast : ord ((e₁ + 1 : ℕ) : K) = 0 :=
    hk _ (natCast_mem k _) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero e₁))
  have hdπσ' : OrdGe ord (d' π) (ord π + δ₀) := by
    rw [key]
    have h1 : OrdGe ord (μ + d' U / U) δ₀ := by
      refine ho.ge_add (hμ0.mono hδ₀0) ?_
      have := ho.ge_div hdU hU0
      rwa [hUo, sub_zero] at this
    have h2 : ord (π / ((e₁ + 1 : ℕ) : K)) = ord π := by
      rw [ho.div hπ0 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero e₁)), hecast, sub_zero]
    exact ho.ge_mul (ho.ge_neg (OrdGe.of_eq h2)) h1
  have hdπσ : OrdGe ord (d' π) (ord π) := by
    by_cases h0 : d' π = 0
    · exact Or.inl h0
    · have hδ : δ₀ = min 0 (ord (d' π)) := by simp only [hδ₀, h0, ite_false]
      rcases hdπσ' with h | h
      · exact absurd h h0
      · right
        rcases le_total 0 (ord (d' π)) with hle | hle
        · rw [hδ, min_eq_left hle] at h
          linarith
        · rw [hδ, min_eq_right hle] at h
          linarith
  -- step 5: the unit `u`
  have hdπ0 : OrdGe ord (d' π) 0 := hdπσ.mono hσ.le
  have huE' : u ∈ E' := div_mem (hFE' hf) (zpow_mem hπE' j)
  have hdu : OrdGe ord (d' u) 0 :=
    ordGe_derivOn_of_relation hF₀E' hd' ho hσ.le
      (fun a ha => (base 0 le_rfl hdπ0 a ha).1) (fun a ha => (base 0 le_rfl hdπ0 a ha).2)
      huE' (Or.inr huo.ge) (fun i => hkF₀ (hauF i)) hau0 hPu hPu' hpuF₀ hpu0 hpu le_rfl
  have hff : f = π ^ j * u := by
    rw [hu]
    field_simp
  rw [hj, ← hd'F f hf, hff, hd'.mul _ (zpow_mem hπE' j) _ huE', derivOn_zpow hd' hπE' hπ0 j]
  have hjK : OrdGe ord (j : K) 0 := ge_of_mem hk (intCast_mem k j)
  refine ho.ge_add ?_ ?_
  · have h1 := ho.ge_div (ho.ge_mul hjK (OrdGe.of_eq (ord_zpow ho hπ0 j))) hπ0
    have h2 := ho.ge_mul (ho.ge_mul h1 hdπσ) (OrdGe.of_eq huo)
    refine h2.mono ?_
    linarith
  · refine (ho.ge_mul (OrdGe.of_eq (ord_zpow ho hπ0 j)) hdu).mono ?_
    linarith

end QS.MomentField.Puiseux
