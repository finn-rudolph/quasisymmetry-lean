module

public import QS.Lib.MomentFieldOrder
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import QS.Lib.MomentFieldValuationGeneral
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A component of a principal section of an affine domain is seen by a
rational order on any ambient field. This lets the projective pole tests
apply on the image closure, even when the starting place has a smaller
centre. No compatibility of the order with a derivation is needed. -/

namespace QS.FixedVertical

open MomentField

variable {F A Γ : Type*} [Field F] [CommRing A]
  [LinearOrderedCommGroupWithZero Γ]

/-- Divide integer powers of the reference value by their ramification
indices. Comparing common powers gives an order with the same comparisons. -/
private theorem rational (v : Valuation F Γ) {u : Γ} (hu : 0 < u) (hlt : u < 1)
    (h : ∀ x : F, x ≠ 0 → ∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ v x ^ n = u ^ k) :
    ∃ o : F → ℚ, IsOrder o ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → (v a ≤ v b ↔ o b ≤ o a) := by
  classical
  choose n k hn hk using show ∀ x : F, ∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ (x ≠ 0 → v x ^ n = u ^ k) by
    intro x
    by_cases hx : x = 0
    · exact ⟨1,0,one_pos,fun e => (e hx).elim⟩
    obtain ⟨m,j,hm,hj⟩ := h x hx
    exact ⟨m,j,hm,fun _ => hj⟩
  let o (x : F) := (k x : ℚ) / n x
  have pos (x : F) : (0 : ℚ) < n x := by exact_mod_cast hn x
  have cmp (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ o b ≤ o a := by
    rw [← pow_le_pow_iff_left₀ zero_le zero_le (Nat.mul_ne_zero (hn a).ne' (hn b).ne'),
      pow_mul,hk a ha,mul_comm (n a),pow_mul,hk b hb,
      ← zpow_natCast (u ^ k a),← zpow_natCast (u ^ k b),← zpow_mul,← zpow_mul,
      zpow_le_zpow_iff_right_of_lt_one₀ hu hlt]
    unfold o
    rw [div_le_div_iff₀ (pos b) (pos a)]
    norm_cast
  refine ⟨o,⟨?_,?_⟩,cmp⟩
  · intro a b ha hb
    have e : v (a*b) ^ (n a*n b) = u ^ (k a*n b+k b*n a) := by
      rw [map_mul,mul_pow,pow_mul,hk a ha,mul_comm (n a),pow_mul,hk b hb,
        zpow_add₀ hu.ne',zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
    have eq : k (a*b)*(↑(n a*n b) : ℤ) = (k a*n b+k b*n a)*n (a*b) := by
      have inj : Function.Injective (fun i : ℤ => u ^ i) :=
        (show StrictAnti (fun i : ℤ => u ^ i) from
          fun _ _ h' => zpow_lt_zpow_right_of_lt_one₀ hu hlt h').injective
      apply inj
      simp only [zpow_mul,zpow_natCast,← hk _ (mul_ne_zero ha hb),← e,← pow_mul,
        mul_comm (n (a*b))]
    have eq' : (k (a*b) : ℚ)*(n a*n b) = (k a*(n b:ℚ)+k b*(n a:ℚ))*n (a*b) := by
      exact_mod_cast eq
    unfold o
    rw [div_add_div _ _ (pos a).ne' (pos b).ne',
      div_eq_div_iff (pos _).ne' (mul_ne_zero (pos _).ne' (pos _).ne')]
    simpa only [mul_comm (n a : ℚ)] using eq'
  intro a b ha hb hab
  rcases le_max_iff.mp (v.map_add a b) with h'|h'
  · exact (min_le_left _ _).trans ((cmp _ _ hab ha).mp h')
  exact (min_le_right _ _).trans ((cmp _ _ hab hb).mp h')

/-- Dominate the local ring at a prime by a valuation ring. -/
private theorem dominate [Algebra A F] [IsFractionRing A F] (P : Ideal A) [P.IsPrime] :
    ∃ V : ValuationSubring F, ∀ a : A, V.valuation (algebraMap A F a) ≤ 1 ∧
      (V.valuation (algebraMap A F a) < 1 ↔ a ∈ P) := by
  let B := Localization.AtPrime P
  have hi (x : P.primeCompl) : IsUnit (algebraMap A F x) := by
    apply isUnit_iff_ne_zero.mpr
    rw [map_ne_zero_iff _ (IsFractionRing.injective A F)]
    exact fun e => x.property (e.symm ▸ P.zero_mem)
  let f : B →+* F := IsLocalization.lift hi
  obtain ⟨V,hV,hf⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨V,fun a => ?_⟩
  rw [← show f (algebraMap A B a) = algebraMap A F a from IsLocalization.lift_eq hi a]
  refine ⟨(V.valuation_le_one_iff _).mpr (hV _),?_⟩
  let g := f.codRestrict V.toSubring hV
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff B P a]
  change V.valuation (g (algebraMap A B a)).val < 1 ↔ _
  rw [← V.valuation_lt_one_iff,IsLocalRing.mem_maximalIdeal,IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff,mem_nonunits_iff]
  exact not_congr ⟨hf.map_nonunit _,fun h => h.map g⟩


/-- An irreducible equation in the polynomial algebra measures all
values there. Algebraicity then makes the value group rational. -/
private theorem principal_under (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Algebra R A] [FaithfulSMul R A] [Algebra.IsIntegral R A]
    [Algebra A F] [IsFractionRing A F] [Algebra R F] [IsScalarTower R A F]
    (P : Ideal A) [P.IsPrime] (g : R) (pg : Prime g) (eq : P.under R = Ideal.span {g}) :
    ∃ o : F → ℚ, IsOrder o ∧ ∀ a : A, a ≠ 0 →
      0 ≤ o (algebraMap A F a) ∧ (0 < o (algebraMap A F a) ↔ a ∈ P) := by
  obtain ⟨V,hV⟩ := dominate (F := F) P
  let v := V.valuation
  let u := v (algebraMap R F g)
  have hv (x : R) : v (algebraMap R F x) ≤ 1 ∧ (v (algebraMap R F x) < 1 ↔ g ∣ x) := by
    rw [IsScalarTower.algebraMap_apply R A F,← Ideal.mem_span_singleton,← eq]
    exact hV _
  have lt : u < 1 := (hv g).2.mpr dvd_rfl
  have inj := (IsFractionRing.injective A F).comp (FaithfulSMul.algebraMap_injective R A)
  let _ : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).mpr
    (by rw [IsScalarTower.algebraMap_eq R A F]; exact inj)
  have pos : 0 < u := v.pos_iff.mpr ((map_ne_zero_iff _
    (FaithfulSMul.algebraMap_injective R F)).mpr pg.ne_zero)
  have pw (a : R) (ha : a ≠ 0) : ∃ n : ℕ, v (algebraMap R F a) = u ^ n := by
    obtain ⟨b,e,nd⟩ := (pg.finiteMultiplicity_iff_ne_zero.mpr ha).exists_eq_pow_mul_and_not_dvd
    have hb := (hv b).1.eq_or_lt.resolve_right (mt (hv b).2.mp nd)
    refine ⟨multiplicity g a,?_⟩
    conv_lhs => rw [e,map_mul,map_pow,map_mul,map_pow,hb,mul_one]
  let K := FractionRing R
  let _ : Algebra K F := FractionRing.liftAlgebra R F
  let _ := isAlgebraic_of_isFractionRing R A K F
  have power (x : F) (hx : x ≠ 0) : ∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ v x ^ n = u ^ k := by
    obtain ⟨n,y,hn,_,e⟩ := v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
    obtain ⟨a,b,bn,hab⟩ := IsFractionRing.div_surjective R y
    have an : a ≠ 0 := by
      intro za
      rw [← hab,za,map_zero,zero_div,map_zero,map_zero] at e
      exact pow_ne_zero n (v.ne_zero_iff.mpr hx) e
    obtain ⟨i,hi⟩ := pw a an
    obtain ⟨j,hj⟩ := pw b (nonZeroDivisors.ne_zero bn)
    refine ⟨n,(i:ℤ)-j,hn,?_⟩
    rw [e,← hab,map_div₀,← IsScalarTower.algebraMap_apply R K F,
      ← IsScalarTower.algebraMap_apply R K F,map_div₀,hi,hj,zpow_natCast_sub_natCast₀ pos.ne']
  obtain ⟨o,ho,cmp⟩ := rational v pos lt power
  refine ⟨o,ho,fun a ha => ?_⟩
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr ha
  have h₁ := cmp _ _ hn one_ne_zero
  have h₂ := cmp _ _ one_ne_zero hn
  rw [map_one,ho.one] at h₁ h₂
  exact ⟨h₁.mp (hV a).1,(not_le.symm.trans (not_congr h₂.symm)).trans
    (not_le.trans (hV a).2)⟩

variable [IsDomain A]

private theorem affine (k : Type*) [Field k] [Algebra k A] [Algebra.FiniteType k A]
    (P : Ideal A) [P.IsPrime] (hn : P ≠ ⊥) (h : P.height ≤ 1) :
    ∃ o : FractionRing A → ℚ, IsOrder o ∧ ∀ a : A, a ≠ 0 →
      0 ≤ o (algebraMap A (FractionRing A) a) ∧
      (0 < o (algebraMap A (FractionRing A) a) ↔ a ∈ P) := by
  let _ := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨n,f,hf,hi⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let _ : Algebra R A := f.toRingHom.toAlgebra
  let _ : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hf
  let _ : Algebra.IsIntegral R A := ⟨hi⟩
  have ht : (P.under R).height = 1 := by
    have hp := Ideal.under_ne_bot R hn
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under R) P] at h
    exact le_antisymm (le_trans le_self_add h) (by simpa [Order.one_le_iff_ne_zero])
  obtain ⟨g,hg,pg⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot
    (show (P.under R).IsPrime from inferInstance) (Ideal.under_ne_bot R hn)
  exact principal_under R P g pg ((P.under R).eq_span_singleton_of_height_eq_one ht hg pg)

/-- For each minimal prime over a nonzero principal ideal, lift its
generic point to the whole ambient field. Normalize the order there. -/
public theorem component_order (k : Type*) [Field k] [Algebra k A] [Algebra.FiniteType k A]
    (f : A →+* F) (hf : Function.Injective f) {m : A} (hm : m ≠ 0)
    {P : Ideal A} (hp : P ∈ (Ideal.span {m}).minimalPrimes) :
    ∃ o : F → ℚ, IsOrder o ∧ o (f m) = 1 ∧
      ∀ a : A, OrdGe o (f a) 0 ∧ (f a = 0 ∨ 0 < o (f a) ↔ a ∈ P) := by
  let _ := Algebra.FiniteType.isNoetherianRing k A
  let _ := hp.isPrime
  have mem := hp.le (Ideal.mem_span_singleton_self m)
  have hn : P ≠ ⊥ := fun h => hm (Ideal.mem_bot.mp (h ▸ mem))
  obtain ⟨o,ho,hs⟩ := affine k P hn
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp)
  let g : FractionRing A →+* F := IsFractionRing.lift hf
  obtain ⟨u,hu,he⟩ := exists_isOrder_extend_general g ho
  have comp (a : A) (ha : a ≠ 0) : 0 ≤ u (f a) ∧ (0 < u (f a) ↔ a ∈ P) := by
    have eq := he (algebraMap A (FractionRing A) a)
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha)
    rw [show g (algebraMap A (FractionRing A) a) = f a from IsFractionRing.lift_algebraMap hf a] at eq
    rw [eq]; exact hs _ ha
  have pos := (comp m hm).2.mpr mem
  refine ⟨fun x => u x / u (f m),⟨?_,?_⟩,div_self pos.ne',fun a => ?_⟩
  · intro a b ha hb
    rw [hu.mul a b ha hb,add_div]
  · intro a b ha hb hab
    rw [min_div_div_right pos.le]
    exact div_le_div_of_nonneg_right (hu.add a b ha hb hab) pos.le
  by_cases ha : a = 0
  · simp [ha,OrdGe]
  rw [map_eq_zero_iff _ hf,or_iff_right ha,lt_div_iff₀ pos,zero_mul]
  exact ⟨.inr (div_nonneg (comp a ha).1 pos.le),(comp a ha).2⟩

end QS.FixedVertical
